module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_section_rehit_analytic_witness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_normal_tractor_prolongation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_amplitude_metric_entry_germ_eq_of_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_records_complex
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_formal_marked_normal_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_finite_physical_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_rehit_optical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_rehit_chart_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_rehit_overlap_factors_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_source_to_physical_hit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_tube_shrink_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_finite_section_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_hit_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_moser_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_normal_dev_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_optics_geom_v1
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import ProjectiveTwistorEinsteinGerms.Curvature.FrameContraction
public import ProjectiveTwistorEinsteinGerms.Curvature.WaveMetricGeometry
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMetricTaylorCurvature
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMarkedMetricTaylor
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualTaylorGerm
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Formal.MetricNaturality
public import ProjectiveTwistorEinsteinGerms.Formal.ParallelRicci
public import ProjectiveTwistorEinsteinGerms.Formal.OriginalCoefficientAlgebra
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-! The concrete six-component construction with the analytic physical re-hit fields retained. -/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualNonlinearMetricPullback (jacobian pullback)
open ActualMarkedMetricTaylor (matrixTaylor)
open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)
open FormalNormalMetric FormalMetricNaturality
open scoped Topology BigOperators

/-! ### Part 1: Elementary Tractor Algebra, Bundle Completion, and `JetAlgebra N` Helpers -/

private theorem fsc_trMu_single_zero : trMu (Pi.single (0 : Fin 6) (1 : ℂ)) = 0 := by
  funext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [trMu, trIdx]

private theorem fsc_trMu_single_five : trMu (Pi.single (5 : Fin 6) (1 : ℂ)) = 0 := by
  funext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [trMu, trIdx]

private theorem fsc_bundleForm_trVec (σ₁ ρ₁ σ₂ ρ₂ : ℂ) :
    bundleForm (trFormMatAt FixedTangent.metric) (trVec σ₁ 0 ρ₁) (trVec σ₂ 0 ρ₂) =
      σ₁ * ρ₂ + ρ₁ * σ₂ := by
  have h00 : trFormAt FixedTangent.metric (Pi.single 0 1) (Pi.single 0 1) = 0 := by
    simp [trFormAt, fsc_trMu_single_zero, metricPair]
  have h05 : trFormAt FixedTangent.metric (Pi.single 0 1) (Pi.single 5 1) = 1 := by
    simp [trFormAt, fsc_trMu_single_zero, fsc_trMu_single_five, metricPair]
  have h50 : trFormAt FixedTangent.metric (Pi.single 5 1) (Pi.single 0 1) = 1 := by
    simp [trFormAt, fsc_trMu_single_zero, fsc_trMu_single_five, metricPair]
  have h55 : trFormAt FixedTangent.metric (Pi.single 5 1) (Pi.single 5 1) = 0 := by
    simp [trFormAt, fsc_trMu_single_five, metricPair]
  simp only [bundleForm, dotProduct, Matrix.mulVec, Fin.sum_univ_six, trFormMatAt,
    Matrix.of_apply, trVec]
  norm_num [h00, h05, h50, h55]

private theorem fsc_trMu_trVec (σ : ℂ) (μ : Point) (ρ : ℂ) : trMu (trVec σ μ ρ) = μ := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [trMu, trVec, trIdx, trUnIdx]

private theorem fsc_trFormAt_trX (m : Matrix Index Index ℂ) (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trFormAt m (trVec σ μ ρ) trX = σ := by
  have hμX : trMu trX = 0 := fsc_trMu_trVec 0 0 1
  unfold trFormAt
  rw [hμX]
  simp [trX, trVec, metricPair]

private theorem fsc_metricPair_gradient (g : MetricField) (s : Point → ℂ) (x : Point)
    (hdet : (g x).det ≠ 0) (v : Point) :
    metricPair (g x) v (normalGradient g s x) = fderiv ℂ s x v := by
  have hmul : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have h1 : metricPair (g x) v (normalGradient g s x) =
      ∑ i : Index, v i * fderiv ℂ s x (Pi.single i 1) := by
    unfold metricPair normalGradient
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rfl
  have hv : (∑ i : Index, v i • Pi.single i (1 : ℂ)) = v := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc metricPair (g x) v (normalGradient g s x)
      = ∑ i : Index, v i * fderiv ℂ s x (Pi.single i 1) := h1
    _ = fderiv ℂ s x (∑ i : Index, v i • Pi.single i (1 : ℂ)) := by simp
    _ = fderiv ℂ s x v := congrArg _ hv

private theorem fsc_smul_matrix_inv {c : ℂ} (hc : c ≠ 0) {M : Matrix Index Index ℂ}
    (hM : M.det ≠ 0) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM)]

private theorem fsc_selected_vs_prolongation (χ : Point → Point) (g : MetricField) (σ : Point → ℂ)
    (Λ : ℂ) (x : Point) (hσ : σ x ≠ 0) (hdh : (pullback χ g x).det ≠ 0) :
    let g_aux : MetricField := normalRescaledMetric (pullback χ g) σ
    (∀ q : Fin 6, q ≠ 5 → selectedAuxiliaryTractor χ g σ Λ x q = normalProlongationI g_aux σ x q) ∧
    selectedAuxiliaryTractor χ g σ Λ x 5 - normalProlongationI g_aux σ x 5 =
      (normalProlongationLambda g_aux σ x - Λ) / (6 * σ x) := by
  intro g_aux
  let h : MetricField := pullback χ g
  have hσ2 : σ x ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hinv_aux : (g_aux x)⁻¹ = (σ x ^ 2)⁻¹ • (h x)⁻¹ :=
    fsc_smul_matrix_inv hσ2 hdh
  have hcoordI : normalTractorCoordinatePullback χ x (trI Λ) = trI Λ := by
    unfold normalTractorCoordinatePullback trI
    rw [fsc_trMu_trVec, Matrix.mulVec_zero]
    rfl
  have hU_eq : normalScaleUpsilon h σ x = σ x • normalGradient g_aux σ x := by
    unfold normalScaleUpsilon normalGradient
    rw [hinv_aux, Matrix.smul_mulVec, smul_smul]
    congr 1
    field_simp [hσ]
  have hgrad_eq : (σ x)⁻¹ • ((0 : Point) + (1 : ℂ) • normalScaleUpsilon h σ x) =
      normalGradient g_aux σ x := by
    rw [zero_add, one_smul, hU_eq, smul_smul, inv_mul_cancel₀ hσ, one_smul]
  have hpair_eq : metricPair (h x) (normalScaleUpsilon h σ x) (normalScaleUpsilon h σ x) =
      metricPair (g_aux x) (normalGradient g_aux σ x) (normalGradient g_aux σ x) := by
    rw [hU_eq]
    unfold metricPair g_aux normalRescaledMetric
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]
    ring
  have hsel : selectedAuxiliaryTractor χ g σ Λ x =
      trVec (σ x) (normalGradient g_aux σ x)
        ((σ x)⁻¹ * (-Λ / 6 - (1 / 2 : ℂ) *
          metricPair (g_aux x) (normalGradient g_aux σ x) (normalGradient g_aux σ x))) := by
    unfold selectedAuxiliaryTractor
    rw [hcoordI]
    unfold normalTractorScaleChange trI
    dsimp only
    rw [fsc_trMu_trVec]
    have h0 : (trVec (1 : ℂ) 0 (-Λ / 6)) 0 = 1 := rfl
    have h5 : (trVec (1 : ℂ) 0 (-Λ / 6)) 5 = -Λ / 6 := rfl
    change trVec (σ x * (trVec (1 : ℂ) 0 (-Λ / 6)) 0)
        ((σ x)⁻¹ • ((0 : Point) + (trVec (1 : ℂ) 0 (-Λ / 6)) 0 • normalScaleUpsilon h σ x))
        ((σ x)⁻¹ * ((trVec (1 : ℂ) 0 (-Λ / 6)) 5 - metricPair (h x) (normalScaleUpsilon h σ x) 0 -
          ((trVec (1 : ℂ) 0 (-Λ / 6)) 0 / 2) *
            metricPair (h x) (normalScaleUpsilon h σ x) (normalScaleUpsilon h σ x))) = _
    rw [h0, h5, mul_one, hgrad_eq, hpair_eq]
    have hzero : metricPair (h x) (normalScaleUpsilon h σ x) 0 = 0 := by
      simp [metricPair]
    rw [hzero, sub_zero]
  constructor
  · intro q hq5
    rw [hsel]
    unfold normalProlongationI
    fin_cases q
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hq5
  · rw [hsel]
    unfold normalProlongationI normalProlongationLambda
    have h5a : trVec (σ x) (normalGradient g_aux σ x)
        ((σ x)⁻¹ * (-Λ / 6 - (1 / 2 : ℂ) *
          metricPair (g_aux x) (normalGradient g_aux σ x) (normalGradient g_aux σ x))) 5 =
        (σ x)⁻¹ * (-Λ / 6 - (1 / 2 : ℂ) *
          metricPair (g_aux x) (normalGradient g_aux σ x) (normalGradient g_aux σ x)) := rfl
    have h5b : trVec (σ x) (normalGradient g_aux σ x) (normalProlongationRho g_aux σ x) 5 =
        normalProlongationRho g_aux σ x := rfl
    rw [h5a, h5b]
    field_simp [hσ]
    ring

private theorem fsc_residue_parameter (N : ℕ) : residue N (parameter N) = 0 :=
  residue_parameter N

private def fsc_finiteSpatialMetricTaylor (N : ℕ) (g : ℂ → MetricField) :
    FormalNormalMetric.Metric (JetAlgebra N) :=
  fun i j d => jetTrunc N (fun e => MvPowerSeries.coeff d
    (spatialTaylorSlice (fun z => g z.1 z.2 i j) e))

private theorem fsc_residue_jetTrunc (N : ℕ) (f : ℂ → ℂ) : residue N (jetTrunc N f) = f 0 := by
  unfold jetTrunc jetTruncPoly
  rw [residue_mk, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range N,
      (Polynomial.C (ampTaylorCoeff f (k + 1)) * Polynomial.X ^ (k + 1)).eval 0 = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [hrest, zero_add]
  simp [ampTaylorCoeff]

private theorem fsc_jetTrunc_congr_germ (N : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold ampTaylorCoeff
  rw [h.iteratedDeriv_eq k]

private theorem fsc_analyticAt_spatial_slice {f : ℂ × Point → ℂ} {ε : ℂ} {x : Point}
    (h : AnalyticAt ℂ f (ε, x)) : AnalyticAt ℂ (fun y => f (ε, y)) x :=
  AnalyticAt.comp_of_eq (g := f) (f := fun y : Point => (ε, y)) h
    (analyticAt_const.prod analyticAt_id) rfl

private theorem fsc_analyticAt_param_slice {f : ℂ × Point → ℂ} {x : Point}
    (h : AnalyticAt ℂ f (0, x)) : AnalyticAt ℂ (fun ε => f (ε, x)) 0 :=
  AnalyticAt.comp_of_eq (g := f) (f := fun ε : ℂ => (ε, x)) h
    (analyticAt_id.prod analyticAt_const) rfl

private theorem fsc_spatialTaylorSlice_at_analytic {f : ℂ × Point → ℂ} {ε : ℂ}
    (h : AnalyticAt ℂ (fun x => f (ε, x)) 0) :
    spatialTaylorSlice f ε = ActualSpinTaylor.taylor (fun x => f (ε, x)) h := by
  simp only [spatialTaylorSlice, dite_eq_left h]

/-! ### Part 2: Formal-to-Actual Einstein, Free Records, and Flat `ε = 0` Reduction -/

private theorem fsc_spatialTaylorSlice_coeff_analytic (f : ℂ × Point → ℂ)
    (hf : AnalyticAt ℂ f (0, 0)) (d : Index →₀ ℕ) :
    AnalyticAt ℂ (fun e => MvPowerSeries.coeff d (spatialTaylorSlice f e)) 0 := by
  have aux : ∀ n : ℕ, ∀ (a : Index →₀ ℕ), a.degree = n →
      ∀ F : ℂ × Point → ℂ, AnalyticAt ℂ F (0, 0) →
        AnalyticAt ℂ (fun e => MvPowerSeries.coeff a (spatialTaylorSlice F e)) 0 := by
    intro n
    induction n with
    | zero =>
      intro a ha F hF
      obtain rfl := (Finsupp.degree_eq_zero_iff a).mp ha
      have near : Tendsto (fun e : ℂ => (e, (0 : Point))) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      apply (fsc_analyticAt_param_slice hF).congr
      filter_upwards [near.eventually hF.eventually_analyticAt] with e he
      rw [fsc_spatialTaylorSlice_at_analytic (fsc_analyticAt_spatial_slice he),
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ActualSpinTaylor.taylor_value]
    | succ n ih =>
      intro a ha F hF
      have aNe : a ≠ 0 := by intro h; subst h; simp at ha
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra h
        exact aNe (Finsupp.ext fun i => by by_contra hi; exact h ⟨i, hi⟩)
      let b := a - Finsupp.single i 1
      have hb : b + Finsupp.single i 1 = a :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
      have hdeg : b.degree = n := by
        have he := congrArg (fun c : Index →₀ ℕ => c.degree) hb
        change (b + Finsupp.single i 1).degree = a.degree at he
        rw [map_add, Finsupp.degree_single, ha] at he
        exact Nat.add_right_cancel he
      let D := coordinatePartial i F
      have hD : AnalyticAt ℂ D (0, 0) := analyticAt_coordinatePartial hF i
      have aD := ih b hdeg D hD
      have nz : ((b i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b i)
      have near : Tendsto (fun e : ℂ => (e, (0 : Point))) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      apply (aD.div_const (c := (b i : ℂ) + 1)).congr
      filter_upwards [near.eventually hF.eventually_analyticAt,
        near.eventually hD.eventually_analyticAt] with e he hd
      have hSlice := fsc_analyticAt_spatial_slice he
      rw [fsc_spatialTaylorSlice_at_analytic (fsc_analyticAt_spatial_slice hd),
        fsc_spatialTaylorSlice_at_analytic hSlice]
      change MvPowerSeries.coeff b (ActualSpinTaylor.taylor
        (coordPartial i (fun y => F (e, y))) _) / ((b i : ℂ) + 1) = _
      rw [ActualSpinTaylor.taylor_coordPartial _ hSlice i, MvPowerSeries.coeff_pderiv, hb,
        mul_div_cancel_right₀ _ nz]
  exact aux d.degree d rfl f hf

private theorem fsc_mapMetric_inverse {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (g : FormalNormalMetric.Metric R)
    (hu : IsUnit g.det) :
    mapMetric φ (FormalNormalMetric.inverse g) = FormalNormalMetric.inverse (mapMetric φ g) := by
  unfold FormalNormalMetric.inverse
  symm
  apply Matrix.inv_eq_left_inv
  rw [← map_mul, Matrix.nonsing_inv_mul g hu, map_one]

private theorem fsc_mapSeries_christoffel {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (g : FormalNormalMetric.Metric R)
    (hu : IsUnit g.det) (i j k : Index) :
    mapSeries φ (christoffel g i j k) = christoffel (mapMetric φ g) i j k := by
  simp only [christoffel, map_sum, map_mul, mapSeries_christoffelLower]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := congrArg (fun M : FormalNormalMetric.Metric S => M i a) (fsc_mapMetric_inverse φ g hu)
  change mapSeries φ (FormalNormalMetric.inverse g i a) =
    FormalNormalMetric.inverse (mapMetric φ g) i a at he
  rw [he]

private theorem fsc_mapSeries_curvature {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (g : FormalNormalMetric.Metric R)
    (hu : IsUnit g.det) (a b c e : Index) :
    mapSeries φ (FormalMetricCurvature.curvature g a b c e) =
      FormalMetricCurvature.curvature (mapMetric φ g) a b c e := by
  simp only [FormalMetricCurvature.curvature, map_sub, map_add, map_sum, map_mul,
    mapSeries_pderiv, fsc_mapSeries_christoffel φ g hu]

private theorem fsc_mapSeries_ricci {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (g : FormalNormalMetric.Metric R)
    (hu : IsUnit g.det) (b c : Index) :
    mapSeries φ (FormalParallelRicci.ricci g b c) =
      FormalParallelRicci.ricci (mapMetric φ g) b c := by
  simp only [FormalParallelRicci.ricci, map_sum, fsc_mapSeries_curvature φ g hu]

private theorem fsc_mapSeries_curvatureJet {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (g : FormalNormalMetric.Metric R)
    (hu : IsUnit g.det) (r : ℕ) :
    ∀ v : FormalOrderedTensorSlots.Slots r → Index,
      mapSeries φ (FormalOrderedCovariantJets.curvatureJet g r v) =
        FormalOrderedCovariantJets.curvatureJet (mapMetric φ g) r v := by
  have hfull : ∀ v : FormalOrderedTensorSlots.Slots 0 → Index,
      mapSeries φ (FormalOrderedCovariantJets.fullCurvature g v) =
        FormalOrderedCovariantJets.fullCurvature (mapMetric φ g) v := fun v => by
    simp only [FormalOrderedCovariantJets.fullCurvature, map_sum, map_mul,
      fsc_mapSeries_curvature φ g hu, mapMetric_apply]
  have hstep : ∀ {s : ℕ} (F : FormalOrderedCovariantJets.Tensor R s)
      (v : FormalOrderedTensorSlots.Slots (s + 1) → Index),
      mapSeries φ (FormalOrderedCovariantJets.step g F v) =
        FormalOrderedCovariantJets.step (mapMetric φ g) (fun w => mapSeries φ (F w)) v :=
    fun F v => by
      simp only [FormalOrderedCovariantJets.step_apply, map_sub, map_sum, map_mul,
        mapSeries_pderiv, fsc_mapSeries_christoffel φ g hu]
  have hjet : ∀ (T : FormalOrderedCovariantJets.Tensor R 0) (s : ℕ)
      (v : FormalOrderedTensorSlots.Slots s → Index),
      mapSeries φ (FormalOrderedCovariantJets.jet g T s v) =
        FormalOrderedCovariantJets.jet (mapMetric φ g) (fun w => mapSeries φ (T w)) s v := by
    intro T s
    induction s with
    | zero => intro v; rfl
    | succ s ih =>
      intro v
      rw [FormalOrderedCovariantJets.jet_succ, FormalOrderedCovariantJets.jet_succ, hstep]
      rw [show (fun w => mapSeries φ (FormalOrderedCovariantJets.jet g T s w)) =
        FormalOrderedCovariantJets.jet (mapMetric φ g) (fun w => mapSeries φ (T w)) s from
        funext ih]
  intro v
  have he := hjet (FormalOrderedCovariantJets.fullCurvature g) r v
  rw [show (fun w => mapSeries φ (FormalOrderedCovariantJets.fullCurvature g w)) =
    FormalOrderedCovariantJets.fullCurvature (mapMetric φ g) from funext hfull] at he
  exact he

private theorem fsc_recordOver_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (g : FormalNormalMetric.Metric R)
    (hu : IsUnit g.det) (Λ : R) (r : ℕ) (p : FiniteCurvature.ProjectionRow r) :
    recordOver (mapMetric φ g) (φ Λ) r p = φ (recordOver g Λ r p) := by
  have hraw : originRawOver (mapMetric φ g) = fun w a b c d => φ (originRawOver g w a b c d) := by
    funext w a b c d
    unfold originRawOver
    rw [← fsc_mapSeries_curvatureJet φ g hu]
    exact MvPowerSeries.constantCoeff_map _ _
  unfold recordOver coefficientMapOver atOrderJetOver
  rw [hraw]
  simp only [map_sub, map_mul, map_sum, AlgHom.commutes]

private def fsc_gfAmp : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  add_mem' := fun hf hg => hf.add hg
  mul_mem' := fun hf hg => hf.mul hg
  algebraMap_mem' := fun _ => analyticAt_const

private def fsc_gfAmpValue (e : ℂ) : fsc_gfAmp →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : ℂ => ℂ) e).comp fsc_gfAmp.val

private theorem fsc_gfAmpValue_apply (e : ℂ) (x : fsc_gfAmp) : x.val e = fsc_gfAmpValue e x := rfl

private def fsc_gfAmpTrunc (hRing : T_6_jet_trunc_ring_hom) (N : ℕ) :
    fsc_gfAmp →ₐ[ℂ] JetAlgebra N where
  toFun f := jetTrunc N f.val
  map_one' := by
    change jetTrunc N (fun _ => 1) = 1
    rw [(hRing N (fun _ => 1) (fun _ => 1) analyticAt_const analyticAt_const).2.2 1, map_one]
  map_zero' := by
    change jetTrunc N (fun _ => 0) = 0
    rw [(hRing N (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0, map_zero]
  map_add' f g := (hRing N f.val g.val f.property g.property).1
  map_mul' f g := (hRing N f.val g.val f.property g.property).2.1
  commutes' c := (hRing N (fun _ => c) (fun _ => c) analyticAt_const analyticAt_const).2.2 c

private def fsc_gfAmpLinear (Λ : ℂ) : fsc_gfAmp :=
  ⟨fun e => e * Λ, analyticAt_id.fun_mul analyticAt_const⟩

private theorem fsc_gfAmpTrunc_linear (hRing : T_6_jet_trunc_ring_hom)
    (hRem : T_6_jet_trunc_of_remainder) (N : ℕ) (Λ : ℂ) :
    fsc_gfAmpTrunc hRing N (fsc_gfAmpLinear Λ) = generationFormalLambda N Λ := by
  change jetTrunc N (fun e : ℂ => e * Λ) = _
  have key : jetTrunc N (fun e : ℂ => e * Λ) =
      Polynomial.aeval (parameter N) (Polynomial.X * Polynomial.C Λ) := by
    change _ = Polynomial.aeval (AdjoinRoot.root (vanishingPolynomial N)) _
    rw [AdjoinRoot.aeval_eq]
    apply hRem N _ (fun _ => 0) _ analyticAt_const
    filter_upwards with e
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, mul_zero, add_zero]
  rw [key, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

private theorem fsc_gfJointRicci (g : ℂ → MetricField) (u : ℂ × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) u)
    (det : (g u.1 u.2).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y : ℂ × Point => generationRicci (g y.1) y.2 b c) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  have raised : ∀ a c' m, AnalyticAt ℂ (fun y : ℂ × Point =>
      raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c' m) u := fun a c' m => by
    unfold raisedCurvature
    exact ((analyticAt_coordinatePartial (conn b c' m) a).fun_sub
      (analyticAt_coordinatePartial (conn a c' m) b)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((conn a n m).fun_mul (conn b c' n)).fun_sub ((conn b n m).fun_mul (conn a c' n)))
  unfold generationRicci WaveMetricGeometry.ricci
  refine Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun d _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det a d).fun_mul ?_
  unfold CoordinateFields.curvature
  exact Finset.analyticAt_fun_sum Finset.univ fun m _ => (reg d m).fun_mul (raised a c m)

private theorem fsc_gfTaylor_ricci (g : MetricField) (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hd : (g 0).det ≠ 0) (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) (b c : Index)
    (ha : AnalyticAt ℂ (fun x => generationRicci g x b c) 0) :
    ActualSpinTaylor.taylor (fun x => generationRicci g x b c) ha =
      FormalParallelRicci.ricci (matrixTaylor g hg) b c := by
  have hinv : ∀ a d, AnalyticAt ℂ (fun x => ordinaryMetricInverse g x a d) 0 :=
    fun a d => AnalyticMatrixInverse.analyticAt_inverse_component g hg hd a d
  have hcur : ∀ a d, AnalyticAt ℂ
      (fun x => CoordinateFields.curvature g (ordinaryMetricInverse g) x a b c d) 0 :=
    fun a d => ActualFullRiemannJets.analyticAt_curvature g 0 hg hd a b c d
  have hterm : ∀ a d, AnalyticAt ℂ (fun x => ordinaryMetricInverse g x a d *
      CoordinateFields.curvature g (ordinaryMetricInverse g) x a b c d) 0 :=
    fun a d => (hinv a d).fun_mul (hcur a d)
  have hrow : ∀ a, AnalyticAt ℂ (fun x => ∑ d : Index, ordinaryMetricInverse g x a d *
      CoordinateFields.curvature g (ordinaryMetricInverse g) x a b c d) 0 :=
    fun a => Finset.univ.analyticAt_fun_sum fun d _ => hterm a d
  have hIT : FormalNormalMetric.inverse (matrixTaylor g hg) * matrixTaylor g hg = 1 :=
    Matrix.nonsing_inv_mul _ (ActualMarkedMetricTaylor.matrixTaylor_det_isUnit g hg hd)
  calc ActualSpinTaylor.taylor (fun x => generationRicci g x b c) ha
      = ∑ a : Index, ActualSpinTaylor.taylor (fun x => ∑ d : Index,
          ordinaryMetricInverse g x a d *
            CoordinateFields.curvature g (ordinaryMetricInverse g) x a b c d) (hrow a) :=
        ActualSpinTaylor.taylor_finset_sum Finset.univ _ hrow
    _ = ∑ a : Index, ∑ d : Index, FormalNormalMetric.inverse (matrixTaylor g hg) a d *
          ∑ m : Index, matrixTaylor g hg d m *
            FormalMetricCurvature.curvature (matrixTaylor g hg) a b c m := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ActualSpinTaylor.taylor_finset_sum Finset.univ _ (hterm a)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← ActualMetricTaylorCurvature.taylor_inverse_entry g hg hd a d,
          ← ActualMetricTaylorCurvature.taylor_curvature g hg hd hs a b c d]
        exact ActualSpinTaylor.taylor_mul _ _ (hinv a d) (hcur a d)
    _ = ∑ a : Index, FormalMetricCurvature.curvature (matrixTaylor g hg) a b c a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        calc ∑ d : Index, FormalNormalMetric.inverse (matrixTaylor g hg) a d *
              ∑ m : Index, matrixTaylor g hg d m *
                FormalMetricCurvature.curvature (matrixTaylor g hg) a b c m
            = ∑ m : Index, (FormalNormalMetric.inverse (matrixTaylor g hg) * matrixTaylor g hg) a m *
                FormalMetricCurvature.curvature (matrixTaylor g hg) a b c m := by
              simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
          _ = FormalMetricCurvature.curvature (matrixTaylor g hg) a b c a := by
              rw [hIT, Finset.sum_eq_single a]
              · rw [Matrix.one_apply_eq, one_mul]
              · intro m _ hm; rw [Matrix.one_apply_ne' hm, zero_mul]
              · intro h; exact absurd (Finset.mem_univ a) h
    _ = FormalParallelRicci.ricci (matrixTaylor g hg) b c := rfl

open Classical in
private def fsc_gfCutTaylor (g : ℂ → MetricField) (ρ : ℝ) (e : ℂ) : FormalNormalMetric.Metric ℂ :=
  fun i j => if e ∈ Metric.ball (0 : ℂ) ρ then spatialTaylorSlice (fun z => g z.1 z.2 i j) e
    else MvPowerSeries.C (FixedTangent.metric i j)

private def fsc_gfFamily (g : ℂ → MetricField) {ρ : ℝ} (hρ : 0 < ρ)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) :
    FormalNormalMetric.Metric fsc_gfAmp :=
  fun i j d => ⟨fun e => MvPowerSeries.coeff d (fsc_gfCutTaylor g ρ e i j), by
    apply (fsc_spatialTaylorSlice_coeff_analytic _ (hol i j) d).congr
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with e he
    simp only [fsc_gfCutTaylor, ite_eq_left he]⟩

private theorem fsc_gfFamily_value (g : ℂ → MetricField) {ρ : ℝ} (hρ : 0 < ρ)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) (e : ℂ) :
    mapMetric (fsc_gfAmpValue e) (fsc_gfFamily g hρ hol) = fsc_gfCutTaylor g ρ e := by
  funext i j; apply MvPowerSeries.ext; intro d
  rw [mapMetric_apply, MvPowerSeries.coeff_map]; rfl

private theorem fsc_gfFamily_trunc (hRing : T_6_jet_trunc_ring_hom) (N : ℕ) (g : ℂ → MetricField)
    {ρ : ℝ} (hρ : 0 < ρ) (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) :
    mapMetric (fsc_gfAmpTrunc hRing N) (fsc_gfFamily g hρ hol) = fsc_finiteSpatialMetricTaylor N g := by
  funext i j; apply MvPowerSeries.ext; intro d
  rw [mapMetric_apply, MvPowerSeries.coeff_map]
  change jetTrunc N (fun e => MvPowerSeries.coeff d (fsc_gfCutTaylor g ρ e i j)) =
    jetTrunc N (fun e => MvPowerSeries.coeff d (spatialTaylorSlice (fun z => g z.1 z.2 i j) e))
  apply fsc_jetTrunc_congr_germ N
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with e he
  simp only [fsc_gfCutTaylor, ite_eq_left he]

private theorem fsc_gfGoodBall (g : ℂ → MetricField)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (symm : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g z.1 z.2 i j = g z.1 z.2 j i)
    (unit : (g 0 0).det ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ e ∈ Metric.ball (0 : ℂ) ρ, ∀ x ∈ Metric.ball (0 : Point) ρ,
        (∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) (e, x)) ∧
        (∀ i j, g e x i j = g e x j i) ∧ (g e x).det ≠ 0) := by
  have live : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) z :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (hol i j).eventually_analyticAt
  have nearUnit : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), (g z.1 z.2).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun z : ℂ × Point => g z.1 z.2) hol).continuousAt.eventually_ne
      unit
  obtain ⟨r, hr, box⟩ := Metric.eventually_nhds_iff.mp (live.and (symm.and nearUnit))
  refine ⟨r, hr, fun e he x hx => ?_⟩
  exact box (y := (e, x)) (by rw [Prod.dist_eq]; exact max_lt he hx)

private theorem fsc_gfFamily_det_isUnit (g : ℂ → MetricField) {ρ : ℝ} (hρ : 0 < ρ)
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (good : ∀ e ∈ Metric.ball (0 : ℂ) ρ,
      (∀ i j, AnalyticAt ℂ (fun x => g e x i j) 0) ∧ (g e 0).det ≠ 0) :
    IsUnit (fsc_gfFamily g hρ hol).det := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det]
  have hne : ∀ e : ℂ,
      (fsc_gfAmpValue e : fsc_gfAmp →+* ℂ)
        ((MvPowerSeries.constantCoeff : MvPowerSeries Index fsc_gfAmp →+* fsc_gfAmp).mapMatrix
          (fsc_gfFamily g hρ hol)).det ≠ 0 := by
    intro e
    have key := RingHom.map_det (fsc_gfAmpValue e : fsc_gfAmp →+* ℂ)
      ((MvPowerSeries.constantCoeff : MvPowerSeries Index fsc_gfAmp →+* fsc_gfAmp).mapMatrix
        (fsc_gfFamily g hρ hol))
    have hm : (fsc_gfAmpValue e : fsc_gfAmp →+* ℂ).mapMatrix
        ((MvPowerSeries.constantCoeff : MvPowerSeries Index fsc_gfAmp →+* fsc_gfAmp).mapMatrix
          (fsc_gfFamily g hρ hol)) =
        (MvPowerSeries.constantCoeff : MvPowerSeries Index ℂ →+* ℂ).mapMatrix (fsc_gfCutTaylor g ρ e) := by
      rw [← fsc_gfFamily_value g hρ hol e]
      ext i j
      exact (MvPowerSeries.constantCoeff_map (fsc_gfAmpValue e).toRingHom
        (fsc_gfFamily g hρ hol i j)).symm
    rw [key, hm]
    by_cases he : e ∈ Metric.ball (0 : ℂ) ρ
    · have hmat : fsc_gfCutTaylor g ρ e = matrixTaylor (g e) (good e he).1 := by
        funext i j
        simp only [fsc_gfCutTaylor, ite_eq_left he]
        exact fsc_spatialTaylorSlice_at_analytic ((good e he).1 i j)
      rw [hmat, ActualMarkedMetricTaylor.matrixTaylor_value]
      exact (good e he).2
    · have hflat : (MvPowerSeries.constantCoeff : MvPowerSeries Index ℂ →+* ℂ).mapMatrix
          (fsc_gfCutTaylor g ρ e) = FixedTangent.metric := by
        ext i j
        change MvPowerSeries.constantCoeff (fsc_gfCutTaylor g ρ e i j) = FixedTangent.metric i j
        simp only [fsc_gfCutTaylor, ite_eq_right he, MvPowerSeries.constantCoeff_C]
      rw [hflat]
      exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  let f : fsc_gfAmp :=
    ((MvPowerSeries.constantCoeff : MvPowerSeries Index fsc_gfAmp →+* fsc_gfAmp).mapMatrix
      (fsc_gfFamily g hρ hol)).det
  let u : fsc_gfAmp := ⟨fun e => (f.val e)⁻¹, f.property.inv (hne 0)⟩
  refine ⟨⟨f, u, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext; funext e; exact mul_inv_cancel₀ (hne e)
  · apply Subtype.ext; funext e; exact inv_mul_cancel₀ (hne e)

/-- (1) Einstein equation near `0` mod `ε^(N+1)` from `IsFiniteGenerationMetric`. -/
private theorem fsc_formal_to_actual_einstein
    (hRing : T_6_jet_trunc_ring_hom)
    (hRem : T_6_jet_trunc_of_remainder)
    (hGermTaylor : T_6_3_amplitude_metric_entry_germ_eq_of_taylor)
    {N : ℕ} {Λ : ℂ} {uRep : OriginalInputRep} {g : ℂ → MetricField}
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (symm : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g z.1 z.2 i j = g z.1 z.2 j i)
    (hg00 : g 0 0 = FixedTangent.metric)
    (hFin : IsFiniteGenerationMetric N Λ uRep (fsc_finiteSpatialMetricTaylor N g)) :
    ∀ᶠ x in 𝓝 (0 : Point), ∀ b c : Index,
      jetTrunc N (fun ε => generationRicci (g ε) x b c) =
        jetTrunc N (fun ε => (ε * Λ) * g ε x b c) := by
  have unit : (g 0 0).det ≠ 0 := by
    rw [hg00]
    exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  obtain ⟨ρ, hρ, hgood⟩ := fsc_gfGoodBall g hol symm unit
  have hgood0 : ∀ e ∈ Metric.ball (0 : ℂ) ρ,
      (∀ i j, AnalyticAt ℂ (fun x => g e x i j) 0) ∧ (g e 0).det ≠ 0 ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g e x i j = g e x j i) ∧
      ∀ b c, AnalyticAt ℂ (fun x => generationRicci (g e) x b c) 0 := fun e he => by
    have z0 := hgood e he 0 (Metric.mem_ball_self hρ)
    refine ⟨fun i j => fsc_analyticAt_spatial_slice (z0.1 i j), z0.2.2,
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Point) hρ) fun x hx => (hgood e he x hx).2.1,
      fun b c => fsc_analyticAt_spatial_slice (fsc_gfJointRicci g (e, 0) z0.1 z0.2.2 b c)⟩
  have hu : IsUnit (fsc_gfFamily g hρ hol).det :=
    fsc_gfFamily_det_isUnit g hρ hol fun e he => ⟨(hgood0 e he).1, (hgood0 e he).2.1⟩
  rw [Filter.eventually_all]; intro b; rw [Filter.eventually_all]; intro c
  have hRicAn : AnalyticOnNhd ℂ (fun u : ℂ × Point => generationRicci (g u.1) u.2 b c)
      (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Point) ρ) := fun u hu' =>
    fsc_gfJointRicci g u (hgood u.1 hu'.1 u.2 hu'.2).1 (hgood u.1 hu'.1 u.2 hu'.2).2.2 b c
  have hRhsAn : AnalyticOnNhd ℂ (fun u : ℂ × Point => (u.1 * Λ) * g u.1 u.2 b c)
      (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Point) ρ) := fun u hu' =>
    (analyticAt_fst.fun_mul analyticAt_const).fun_mul ((hgood u.1 hu'.1 u.2 hu'.2).1 b c)
  have hformal : mapSeries (fsc_gfAmpTrunc hRing N) (FormalParallelRicci.ricci (fsc_gfFamily g hρ hol) b c) =
      mapSeries (fsc_gfAmpTrunc hRing N) (MvPowerSeries.C (fsc_gfAmpLinear Λ) * fsc_gfFamily g hρ hol b c) := by
    rw [fsc_mapSeries_ricci _ _ hu, fsc_gfFamily_trunc hRing N g hρ hol,
      map_mul, mapSeries_C, fsc_gfAmpTrunc_linear hRing hRem N Λ,
      ← mapMetric_apply (fsc_gfAmpTrunc hRing N), fsc_gfFamily_trunc hRing N g hρ hol]
    exact hFin.2.2.1 b c
  have hTayEq : ∀ d : Index →₀ ℕ,
      jetTrunc N (fun ε => MvPowerSeries.coeff d
        (spatialTaylorSlice (fun u : ℂ × Point => generationRicci (g u.1) u.2 b c) ε)) =
      jetTrunc N (fun ε => MvPowerSeries.coeff d
        (spatialTaylorSlice (fun u : ℂ × Point => (u.1 * Λ) * g u.1 u.2 b c) ε)) := by
    intro d
    have hcoeff := congrArg (MvPowerSeries.coeff d) hformal
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at hcoeff
    have hL : (MvPowerSeries.coeff d (FormalParallelRicci.ricci (fsc_gfFamily g hρ hol) b c)).val =ᶠ[𝓝 (0 : ℂ)]
        fun e => MvPowerSeries.coeff d (spatialTaylorSlice
          (fun u : ℂ × Point => generationRicci (g u.1) u.2 b c) e) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with e he
      obtain ⟨ha, hd, hs, hr⟩ := hgood0 e he
      have hc : fsc_gfAmpValue e (MvPowerSeries.coeff d
          (FormalParallelRicci.ricci (fsc_gfFamily g hρ hol) b c)) =
          MvPowerSeries.coeff d (mapSeries (fsc_gfAmpValue e)
            (FormalParallelRicci.ricci (fsc_gfFamily g hρ hol) b c)) := by
        rw [MvPowerSeries.coeff_map]; rfl
      have hmat : fsc_gfCutTaylor g ρ e = matrixTaylor (g e) ha := by
        funext i j; simp only [fsc_gfCutTaylor, ite_eq_left he]
        exact fsc_spatialTaylorSlice_at_analytic (ha i j)
      rw [fsc_gfAmpValue_apply, hc, fsc_mapSeries_ricci _ _ hu, fsc_gfFamily_value, hmat,
        fsc_spatialTaylorSlice_at_analytic (hr b c), fsc_gfTaylor_ricci (g e) ha hd hs b c (hr b c)]
    have hR : (MvPowerSeries.coeff d (MvPowerSeries.C (fsc_gfAmpLinear Λ) *
        fsc_gfFamily g hρ hol b c)).val =ᶠ[𝓝 (0 : ℂ)]
        fun e => MvPowerSeries.coeff d (spatialTaylorSlice
          (fun u : ℂ × Point => (u.1 * Λ) * g u.1 u.2 b c) e) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with e he
      obtain ⟨ha, _, _, _⟩ := hgood0 e he
      have hc : fsc_gfAmpValue e (MvPowerSeries.coeff d
          (MvPowerSeries.C (fsc_gfAmpLinear Λ) * fsc_gfFamily g hρ hol b c)) =
          MvPowerSeries.coeff d (mapSeries (fsc_gfAmpValue e)
            (MvPowerSeries.C (fsc_gfAmpLinear Λ) * fsc_gfFamily g hρ hol b c)) := by
        rw [MvPowerSeries.coeff_map]; rfl
      have hmat : fsc_gfCutTaylor g ρ e b c = ActualSpinTaylor.taylor (fun x => g e x b c) (ha b c) := by
        simp only [fsc_gfCutTaylor, ite_eq_left he]
        exact fsc_spatialTaylorSlice_at_analytic (ha b c)
      have hmul := ActualSpinTaylor.taylor_mul (fun _ : Point => e * Λ) (fun x => g e x b c)
        analyticAt_const (ha b c)
      rw [ActualSpinTaylor.taylor_constant] at hmul
      have hrhs_an : AnalyticAt ℂ (fun x : Point => (e * Λ) * g e x b c) 0 :=
        analyticAt_const.fun_mul (ha b c)
      rw [fsc_gfAmpValue_apply, hc, map_mul, mapSeries_C, ← mapMetric_apply (fsc_gfAmpValue e),
        fsc_gfFamily_value, hmat,
        fsc_spatialTaylorSlice_at_analytic (f := fun u : ℂ × Point => (u.1 * Λ) * g u.1 u.2 b c) hrhs_an]
      change MvPowerSeries.coeff d (MvPowerSeries.C (e * Λ) * ActualSpinTaylor.taylor _ (ha b c)) = _
      rw [← hmul]
      rfl
    rw [← fsc_jetTrunc_congr_germ N hL, ← fsc_jetTrunc_congr_germ N hR]
    exact hcoeff
  exact hGermTaylor N isOpen_ball (Metric.mem_ball_self hρ) hρ
    (fun u : ℂ × Point => generationRicci (g u.1) u.2 b c)
    (fun u : ℂ × Point => (u.1 * Λ) * g u.1 u.2 b c) hRicAn hRhsAn hTayEq

/-- (2) Complete free records mod `ε^(N+1)` from `IsFiniteGenerationMetric`. -/
private theorem fsc_formal_to_actual_records
    (hRing : T_6_jet_trunc_ring_hom)
    (hRem : T_6_jet_trunc_of_remainder)
    (hCoeffRec : T_a_3_coeff_records_complex)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {uRep : OriginalInputRep} {g : ℂ → MetricField}
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (symm : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g z.1 z.2 i j = g z.1 z.2 j i)
    (hg00 : g 0 0 = FixedTangent.metric)
    (hFin : IsFiniteGenerationMetric N Λ uRep (fsc_finiteSpatialMetricTaylor N g)) :
    ∀ r a₁ j : ℕ,
      jetTrunc N (fun ε => residuePlusComp r (germPlusRecord (ε * Λ) (g ε) r) a₁ j) =
        parameter N * algebraMap ℂ _ (residuePlusComp r (generationPlus uRep r) a₁ j) ∧
      jetTrunc N (fun ε => residueMinusComp r (germMinusRecord (ε * Λ) (g ε) r) a₁ j) =
        parameter N * algebraMap ℂ _ (residueMinusComp r (generationMinus uRep r) a₁ j) := by
  have unit : (g 0 0).det ≠ 0 := by
    rw [hg00]
    exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  obtain ⟨ρ, hρ, hgood⟩ := fsc_gfGoodBall g hol symm unit
  have hgood0 : ∀ e ∈ Metric.ball (0 : ℂ) ρ,
      (∀ i j, AnalyticAt ℂ (fun x => g e x i j) 0) ∧ (g e 0).det ≠ 0 ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g e x i j = g e x j i) := fun e he => by
    have z0 := hgood e he 0 (Metric.mem_ball_self hρ)
    exact ⟨fun i j => fsc_analyticAt_spatial_slice (z0.1 i j), z0.2.2,
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Point) hρ) fun x hx => (hgood e he x hx).2.1⟩
  have hu : IsUnit (fsc_gfFamily g hρ hol).det :=
    fsc_gfFamily_det_isUnit g hρ hol fun e he => ⟨(hgood0 e he).1, (hgood0 e he).2.1⟩
  have hActualRec : ∀ (e : ℂ) (he : e ∈ Metric.ball (0 : ℂ) ρ),
      FreeRecordsOver (matrixTaylor (g e) (hgood0 e he).1) (e * Λ)
        (fun r => germRecordPair (e * Λ) (g e) r) := fun e he => by
    obtain ⟨ha, hd, hs⟩ := hgood0 e he
    apply (hCoeffRec _ (e * Λ) _).2
    intro r
    unfold germRecordPair ActualPointMarkedScalarProjection.framedFamily
    congr 1; congr 1; funext s; congr 1; funext v a b c d
    rw [← ActualMetricTaylorCurvature.taylor_riemannJet (g e) ha hd hs, ActualSpinTaylor.taylor_value]
    simp [FrameContraction.transform_identity]
  have hRecEq : ∀ (r : ℕ) (u : FiniteCurvature.ProjectionRow r),
      recordOver (fsc_finiteSpatialMetricTaylor N g) (generationFormalLambda N Λ) r u =
        jetTrunc N (fun e => FormalOriginalCompletedCurvature.originalAssignment
          (fun j => germRecordPair (e * Λ) (g e) j) (e * Λ) (.inr ⟨r, u⟩)) := by
    intro r u
    rw [← fsc_gfFamily_trunc hRing N g hρ hol, ← fsc_gfAmpTrunc_linear hRing hRem N Λ,
      fsc_recordOver_map _ _ hu]
    change jetTrunc N (recordOver (fsc_gfFamily g hρ hol) (fsc_gfAmpLinear Λ) r u).val = _
    apply fsc_jetTrunc_congr_germ N
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with e he
    obtain ⟨ha, _, _⟩ := hgood0 e he
    have hmat : fsc_gfCutTaylor g ρ e = matrixTaylor (g e) ha := by
      funext i j; simp only [fsc_gfCutTaylor, ite_eq_left he]
      exact fsc_spatialTaylorSlice_at_analytic (ha i j)
    rw [fsc_gfAmpValue_apply, ← fsc_recordOver_map _ _ hu, fsc_gfFamily_value, hmat]
    exact hActualRec e he r u
  intro r a₁ j
  constructor
  · by_cases h : a₁ ≤ r + 4 ∧ j ≤ r
    · let k : Fin (r + 4 + 1) × Fin (r + 1) := (⟨a₁, Nat.lt_succ_of_le h.1⟩, ⟨j, Nat.lt_succ_of_le h.2⟩)
      have h1 := (hRecEq r (0, k)).symm.trans (hFin.2.2.2 r (0, k))
      have hL : (fun e : ℂ => FormalOriginalCompletedCurvature.originalAssignment
          (fun d => germRecordPair (e * Λ) (g e) d) (e * Λ) (.inr ⟨r, 0, k⟩)) =
          fun e => residuePlusComp r (germPlusRecord (e * Λ) (g e) r) a₁ j := by
        funext e; unfold residuePlusComp; rw [dite_eq_left h]; rfl
      have hR : FormalOriginalCompletedCurvature.originalAssignment
          (fun d => (generationPlus uRep d, generationMinus uRep d)) Λ (.inr ⟨r, 0, k⟩) =
          residuePlusComp r (generationPlus uRep r) a₁ j := by
        unfold residuePlusComp; rw [dite_eq_left h]; rfl
      rwa [hL, hR] at h1
    · have hL : (fun e : ℂ => residuePlusComp r (germPlusRecord (e * Λ) (g e) r) a₁ j) = fun _ => 0 := by
        funext e; unfold residuePlusComp; rw [dite_eq_right h]
      have hR : residuePlusComp r (generationPlus uRep r) a₁ j = 0 := by
        unfold residuePlusComp; rw [dite_eq_right h]
      rw [hL, hR, map_zero, mul_zero]
      exact jetCalc.1.2.2.2.1 N
  · by_cases h : a₁ ≤ r ∧ j ≤ r + 4
    · let k : Fin (r + 4 + 1) × Fin (r + 1) := (⟨j, Nat.lt_succ_of_le h.2⟩, ⟨a₁, Nat.lt_succ_of_le h.1⟩)
      have h1 := (hRecEq r (1, k)).symm.trans (hFin.2.2.2 r (1, k))
      have hL : (fun e : ℂ => FormalOriginalCompletedCurvature.originalAssignment
          (fun d => germRecordPair (e * Λ) (g e) d) (e * Λ) (.inr ⟨r, 1, k⟩)) =
          fun e => residueMinusComp r (germMinusRecord (e * Λ) (g e) r) a₁ j := by
        funext e; unfold residueMinusComp; rw [dite_eq_left h]; rfl
      have hR : FormalOriginalCompletedCurvature.originalAssignment
          (fun d => (generationPlus uRep d, generationMinus uRep d)) Λ (.inr ⟨r, 1, k⟩) =
          residueMinusComp r (generationMinus uRep r) a₁ j := by
        unfold residueMinusComp; rw [dite_eq_left h]; rfl
      rwa [hL, hR] at h1
    · have hL : (fun e : ℂ => residueMinusComp r (germMinusRecord (e * Λ) (g e) r) a₁ j) = fun _ => 0 := by
        funext e; unfold residueMinusComp; rw [dite_eq_right h]
      have hR : residueMinusComp r (generationMinus uRep r) a₁ j = 0 := by
        unfold residueMinusComp; rw [dite_eq_right h]
      rw [hL, hR, map_zero, mul_zero]
      exact jetCalc.1.2.2.2.1 N

/-- (3) Flat `ε = 0` metric germ via `T_a_4` clause (3). -/
private theorem fsc_formal_to_actual_flat0
    (hRing : T_6_jet_trunc_ring_hom)
    (hCoeffRec : T_a_3_coeff_records_complex)
    (hUniq : T_a_4_formal_marked_normal_uniqueness)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {uRep : OriginalInputRep} {g : ℂ → MetricField}
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (symm : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g z.1 z.2 i j = g z.1 z.2 j i)
    (hg00 : g 0 0 = FixedTangent.metric)
    (hFin : IsFiniteGenerationMetric N Λ uRep (fsc_finiteSpatialMetricTaylor N g))
    (hEin : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c : Index,
      jetTrunc N (fun ε => generationRicci (g ε) x b c) =
        jetTrunc N (fun ε => (ε * Λ) * g ε x b c)) :
    g 0 =ᶠ[𝓝 (0 : Point)] fun _ => FixedTangent.metric := by
  have unit : (g 0 0).det ≠ 0 := by
    rw [hg00]
    exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  obtain ⟨ρ, hρ, hgood⟩ := fsc_gfGoodBall g hol symm unit
  have hgood0 : ∀ e ∈ Metric.ball (0 : ℂ) ρ,
      (∀ i j, AnalyticAt ℂ (fun x => g e x i j) 0) ∧ (g e 0).det ≠ 0 ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g e x i j = g e x j i) := fun e he => by
    have z0 := hgood e he 0 (Metric.mem_ball_self hρ)
    exact ⟨fun i j => fsc_analyticAt_spatial_slice (z0.1 i j), z0.2.2,
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Point) hρ) fun x hx => (hgood e he x hx).2.1⟩
  have hu : IsUnit (fsc_gfFamily g hρ hol).det :=
    fsc_gfFamily_det_isUnit g hρ hol fun e he => ⟨(hgood0 e he).1, (hgood0 e he).2.1⟩
  have hg0_good := hgood0 0 (Metric.mem_ball_self hρ)
  have hha0 := hg0_good.1
  have hhd0 := hg0_good.2.1
  have hhs0 := hg0_good.2.2
  have hMap0 : mapMetric (residue N) (fsc_finiteSpatialMetricTaylor N g) = matrixTaylor (g 0) hha0 := by
    funext i j; apply MvPowerSeries.ext; intro d
    rw [mapMetric_apply, MvPowerSeries.coeff_map]
    change residue N (jetTrunc N (fun e => MvPowerSeries.coeff d
      (spatialTaylorSlice (fun z => g z.1 z.2 i j) e))) = _
    rw [fsc_residue_jetTrunc, fsc_spatialTaylorSlice_at_analytic (hha0 i j)]
    rfl
  have huFin : IsUnit (fsc_finiteSpatialMetricTaylor N g).det := by
    rw [← fsc_gfFamily_trunc hRing N g hρ hol]
    have hdet := RingHom.map_det (MvPowerSeries.map (fsc_gfAmpTrunc hRing N).toRingHom)
      (fsc_gfFamily g hρ hol)
    change IsUnit ((MvPowerSeries.map (fsc_gfAmpTrunc hRing N).toRingHom).mapMatrix
      (fsc_gfFamily g hρ hol)).det
    rw [← hdet]
    exact hu.map (MvPowerSeries.map (fsc_gfAmpTrunc hRing N).toRingHom)
  have hGeo0 : FormalNormalMetric.GeodesicNormal (matrixTaylor (g 0) hha0) := by
    intro m
    have hgm := congrArg (mapSeries (residue N)) (hFin.2.1 m)
    unfold FormalNormalMetric.quadraticContract at hgm ⊢
    simp only [map_sum, map_mul, map_zero, fsc_mapSeries_christoffel _ _ huFin,
      mapSeries_X, hMap0] at hgm
    exact hgm
  have hRad0 : ∀ᶠ x in 𝓝 (0 : Point), ∀ m : Index,
      (∑ a : Index, ∑ b : Index,
        connection (g 0) (ordinaryMetricInverse (g 0)) x a b m * x a * x b) = 0 := by
    rw [Filter.eventually_all]; intro m
    let Γ := fun a b x => connection (g 0) (ordinaryMetricInverse (g 0)) x a b m
    have hΓ := fun a b => ActualMetricCovariantSlotCommutator.analyticAt_connection (g 0) 0 hha0 hhd0 a b m
    have hcoord : ∀ a : Index, AnalyticAt ℂ (fun x : Point => x a) 0 :=
      fun a => (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt 0
    let T := fun a b x => Γ a b x * x a * x b
    have hT : ∀ a b, AnalyticAt ℂ (T a b) 0 :=
      fun a b => ((hΓ a b).fun_mul (hcoord a)).fun_mul (hcoord b)
    have hsum : ∀ a, AnalyticAt ℂ (fun x => ∑ b : Index, T a b x) 0 :=
      fun a => Finset.univ.analyticAt_fun_sum fun b _ => hT a b
    have hR : AnalyticAt ℂ (fun x => ∑ a : Index, ∑ b : Index, T a b x) 0 :=
      Finset.univ.analyticAt_fun_sum fun a _ => hsum a
    have hTay0 : ActualSpinTaylor.taylor (fun x => ∑ a : Index, ∑ b : Index, T a b x) hR =
        ActualSpinTaylor.taylor (fun _ : Point => (0 : ℂ)) analyticAt_const := by
      rw [ActualSpinTaylor.taylor_finset_sum Finset.univ _ hsum]
      have hsum_eq : (∑ a : Index, ActualSpinTaylor.taylor (fun x => ∑ b : Index, T a b x) (hsum a)) =
          ∑ a : Index, ∑ b : Index,
            FormalNormalMetric.christoffel (matrixTaylor (g 0) hha0) m a b *
              MvPowerSeries.X a * MvPowerSeries.X b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ActualSpinTaylor.taylor_finset_sum Finset.univ (T a) (hT a)]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hp := ActualSpinTaylor.taylor_mul (Γ a b * fun x : Point => x a)
          (fun x : Point => x b) ((hΓ a b).mul (hcoord a)) (hcoord b)
        rw [ActualSpinTaylor.taylor_mul (Γ a b) (fun x : Point => x a) (hΓ a b) (hcoord a),
          ActualRadialNormalBridge.taylor_coordinate a, ActualRadialNormalBridge.taylor_coordinate b,
          ActualMetricTaylorCurvature.taylor_connection (g 0) hha0 hhd0 hhs0 a b m] at hp
        exact hp
      rw [hsum_eq]
      have hgm := hGeo0 m
      unfold FormalNormalMetric.quadraticContract at hgm
      rw [hgm, ActualSpinTaylor.taylor_constant, map_zero]
    exact ActualTaylorGerm.spin_eventuallyEq _ _ hR analyticAt_const hTay0
  have hRic0 : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c : Index,
      WaveMetricGeometry.ricci (g 0) (ordinaryMetricInverse (g 0)) x b c = 0 * g 0 x b c := by
    filter_upwards [hEin] with x hx b c
    have he0 := congrArg (residue N) (hx b c)
    rw [fsc_residue_jetTrunc, fsc_residue_jetTrunc] at he0
    simpa only [generationRicci, zero_mul] using he0
  have hRicFlat : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c : Index,
      WaveMetricGeometry.ricci (fun _ => FixedTangent.metric)
        (ordinaryMetricInverse (fun _ => FixedTangent.metric)) x b c =
        0 * FixedTangent.metric b c :=
    Filter.Eventually.of_forall fun x b c => by
      simpa only [generationRicci, zero_mul] using jetCalc.2.2.2.2.2.2.2.2.2.2.1 x b c
  have hRadFlat : ∀ᶠ x in 𝓝 (0 : Point), ∀ m : Index,
      (∑ a : Index, ∑ b : Index,
        connection (fun _ => FixedTangent.metric)
          (ordinaryMetricInverse (fun _ => FixedTangent.metric)) x a b m * x a * x b) = 0 :=
    Filter.Eventually.of_forall fun x m =>
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        have hc0 : connection (fun _ => FixedTangent.metric)
            (ordinaryMetricInverse (fun _ => FixedTangent.metric)) x a b m = 0 := by
          unfold connection CoordinateCurvature.lowerConnection metricFirst coordPartial
          simp [Matrix.mulVec, dotProduct]
        rw [hc0, zero_mul, zero_mul]
  have hRec0 : ∀ r : ℕ,
      FiniteCurvature.sourceProjection r 0
        (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
          (ActualFullRiemannJets.riemannJet (g 0)) 0) =
      FiniteCurvature.sourceProjection r 0
        (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
          (ActualFullRiemannJets.riemannJet (fun _ => FixedTangent.metric)) 0) := by
    have hFreeG0 : FreeRecordsOver (matrixTaylor (g 0) hha0) 0 (fun _ => (0, 0)) := by
      intro r u
      have h1 := congrArg (residue N) (hFin.2.2.2 r u)
      rw [← fsc_recordOver_map (residue N) _ huFin, hMap0] at h1
      have hlam0 : residue N (generationFormalLambda N Λ) = 0 := by
        unfold generationFormalLambda; rw [map_mul, fsc_residue_parameter, zero_mul]
      rw [hlam0, map_mul, fsc_residue_parameter, zero_mul] at h1
      have h0rhs : FormalOriginalCompletedCurvature.originalAssignment (fun _ => (0, 0)) (0 : ℂ)
          (.inr ⟨r, u⟩) = 0 := by
        rcases u with ⟨s, k⟩; fin_cases s <;> rfl
      rw [h0rhs]
      exact h1
    have hhaF : ∀ i j, AnalyticAt ℂ (fun _ : Point => FixedTangent.metric i j) 0 :=
      fun _ _ => analyticAt_const
    have hhdF : (FixedTangent.metric).det ≠ 0 :=
      (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
    have hhsF : ∀ᶠ _ in 𝓝 (0 : Point), ∀ i j, FixedTangent.metric i j = FixedTangent.metric j i :=
      Filter.Eventually.of_forall fun _ => FixedTangent.metric_symmetric
    have hFreeFlat : FreeRecordsOver (matrixTaylor (fun _ => FixedTangent.metric) hhaF) 0
        (fun _ => (0, 0)) := by
      have hzero_curv : ∀ s v, MvPowerSeries.constantCoeff
          (FormalOrderedCovariantJets.curvatureJet (matrixTaylor (fun _ => FixedTangent.metric) hhaF) s v) = 0 := by
        intro s v
        rw [← ActualMetricTaylorCurvature.taylor_riemannJet (fun _ => FixedTangent.metric) hhaF hhdF hhsF,
          ActualSpinTaylor.taylor_value]
        have hcz : ∀ x, ∀ a b c d, CoordinateFields.curvature (fun _ => FixedTangent.metric)
            (ordinaryMetricInverse (fun _ => FixedTangent.metric)) x a b c d = 0 := by
          intro x a b c d
          unfold CoordinateFields.curvature raisedCurvature connection
            CoordinateCurvature.lowerConnection metricFirst coordPartial
          simp [Matrix.mulVec, dotProduct]
        have hriem0 : ∀ n, ActualFullRiemannJets.riemannJet (fun _ => FixedTangent.metric) n = 0 := by
          intro n
          induction n with
          | zero =>
            funext x w
            exact hcz x (w (.inr 0)) (w (.inr 1)) (w (.inr 2)) (w (.inr 3))
          | succ n ih =>
            rw [ActualFullRiemannJets.riemannJet_succ, ih]
            exact CoordinateCovariantJets.step_zero _ _ n
        rw [hriem0 s]; rfl
      intro r u
      have h0rhs : FormalOriginalCompletedCurvature.originalAssignment (fun _ => (0, 0)) (0 : ℂ)
          (.inr ⟨r, u⟩) = 0 := by
        rcases u with ⟨s, k⟩; fin_cases s <;> rfl
      rw [h0rhs]
      unfold recordOver coefficientMapOver atOrderJetOver originRawOver
      simp [hzero_curv]
    have hG0_sp := (hCoeffRec _ 0 _).1 hFreeG0
    have hFlat_sp := (hCoeffRec _ 0 _).1 hFreeFlat
    have hbridge : ∀ (h : MetricField) (hh : ∀ i j, AnalyticAt ℂ (fun x => h x i j) 0)
        (hd : (h 0).det ≠ 0) (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i) (r : ℕ),
        FiniteCurvature.sourceProjection r 0
          (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
            (ActualFullRiemannJets.riemannJet h) 0) =
        FiniteCurvature.sourceProjection r 0
          (TensorCurvature.rawOfFamily (fun s => TensorCurvature.tensor (r := s)
            (fun (v : Fin s → Index) (a b c d : Index) =>
              MvPowerSeries.constantCoeff
                (FormalOrderedCovariantJets.curvatureJet (matrixTaylor h hh) s
                  (Sum.elim v ![a, b, c, d]))))) := fun h hh hd hs r => by
      unfold ActualPointMarkedScalarProjection.framedFamily
      congr 1; congr 1; funext s; congr 1; funext v a b c d
      rw [← ActualMetricTaylorCurvature.taylor_riemannJet h hh hd hs, ActualSpinTaylor.taylor_value]
      simp [FrameContraction.transform_identity]
    intro r
    rw [hbridge (g 0) hha0 hhd0 hhs0 r, hbridge _ hhaF hhdF hhsF r, hG0_sp r, hFlat_sp r]
  exact hUniq.2.2 (g 0) (fun _ => FixedTangent.metric) 0 hha0 (fun _ _ => analyticAt_const)
    hhs0 (Filter.Eventually.of_forall fun _ => FixedTangent.metric_symmetric) hg00 rfl
    hRic0 hRicFlat hRad0 hRadFlat hRec0

/-- Combined wrapper from `IsFiniteGenerationMetric N Λ uRep (fsc_finiteSpatialMetricTaylor N g)`. -/
private theorem fsc_formal_to_actual_einstein_records_flat0
    (hRing : T_6_jet_trunc_ring_hom)
    (hRem : T_6_jet_trunc_of_remainder)
    (hGermTaylor : T_6_3_amplitude_metric_entry_germ_eq_of_taylor)
    (hCoeffRec : T_a_3_coeff_records_complex)
    (hUniq : T_a_4_formal_marked_normal_uniqueness)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {uRep : OriginalInputRep} {g : ℂ → MetricField}
    (hol : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (symm : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g z.1 z.2 i j = g z.1 z.2 j i)
    (hg00 : g 0 0 = FixedTangent.metric)
    (hFin : IsFiniteGenerationMetric N Λ uRep (fsc_finiteSpatialMetricTaylor N g)) :
    (∀ᶠ x in 𝓝 (0 : Point), ∀ b c : Index,
      jetTrunc N (fun ε => generationRicci (g ε) x b c) =
        jetTrunc N (fun ε => (ε * Λ) * g ε x b c)) ∧
    (∀ r a₁ j : ℕ,
      jetTrunc N (fun ε => residuePlusComp r (germPlusRecord (ε * Λ) (g ε) r) a₁ j) =
        parameter N * algebraMap ℂ _ (residuePlusComp r (generationPlus uRep r) a₁ j) ∧
      jetTrunc N (fun ε => residueMinusComp r (germMinusRecord (ε * Λ) (g ε) r) a₁ j) =
        parameter N * algebraMap ℂ _ (residueMinusComp r (generationMinus uRep r) a₁ j)) ∧
    (g 0 =ᶠ[𝓝 (0 : Point)] fun _ => FixedTangent.metric) := by
  have hEin := fsc_formal_to_actual_einstein hRing hRem hGermTaylor hol symm hg00 hFin
  exact ⟨hEin,
    fsc_formal_to_actual_records hRing hRem hCoeffRec jetCalc hol symm hg00 hFin,
    fsc_formal_to_actual_flat0 hRing hCoeffRec hUniq jetCalc hol symm hg00 hFin hEin⟩

/-! ### Part 3: Shared Core Prolongation Lemma (`fsc_prolongation_witness`) and Part (2) -/

private theorem fsc_completion_idem (Y : StoredRayTuple ℂ) (phys norm : RayTuple K5Chart) :
    normalizedTractorCompletion Y phys norm =
      normalizedTractorCompletion Y phys (normalizedTractorCompletion Y phys norm) := by
  rcases phys with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases norm with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rfl

private theorem fsc_completion_rehit {N : ℕ} {C : GenerationStage N}
    {L : FiniteSourceMetricLift} {Y : ℂ → StoredRayTuple ℂ}
    {phys norm : ℂ → RayTuple K5Chart}
    (h : IsFiniteRehitOpticalComparison C L Y norm) :
    IsFiniteRehitOpticalComparison C L Y
      (fun ε => normalizedTractorCompletion (Y ε) (phys ε) (norm ε)) := by
  obtain ⟨tc, ang, cu, ru, h1, h2⟩ := h
  refine ⟨tc, ang, cu, ru, fun i z hz => ?_, h2⟩
  obtain ⟨U, hUo, hUc, h0U, hτU, htc0, hcu, hru, hUt⟩ := h1 i z hz
  refine ⟨U, hUo, hUc, h0U, hτU, htc0, hcu, hru, fun t ht => ?_⟩
  have hq_eq : ∀ q : Fin 5,
      (fun ε => match normalizedTractorCompletion (Y ε) (phys ε) (norm ε) with
        | (_, _, φ, _, _, Q, _, _, _, _, _) =>
          atlasCoord φ (Q (storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε i z t)))
            i.2 i.1 (ang ε i z t)) i q) =
      (fun ε => match norm ε with
        | (_, _, φ, _, _, Q, _, _, _, _, _) =>
          atlasCoord φ (Q (storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε i z t)))
            i.2 i.1 (ang ε i z t)) i q) := fun q => funext fun ε => by
    rcases phys ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    rcases norm ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    rfl
  have hv_eq : ∀ v : MPt,
      (fun ε => match normalizedTractorCompletion (Y ε) (phys ε) (norm ε) with
        | (_, _, φ, α, _, Q, _, _, _, _, _) =>
          deriv (tc ε i z) t * skyKod φ α Q
            (storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε i z t))) v
            i.2 i.1 (ang ε i z t) i) =
      (fun ε => match norm ε with
        | (_, _, φ, α, _, Q, _, _, _, _, _) =>
          deriv (tc ε i z) t * skyKod φ α Q
            (storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε i z t))) v
            i.2 i.1 (ang ε i z t) i) := fun v => funext fun ε => by
    rcases phys ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    rcases norm ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    rfl
  exact ⟨fun q => (congrArg (jetTrunc N) (hq_eq q)).trans ((hUt t ht).1 q),
    fun v => ((hUt t ht).2 v).trans (congrArg (jetTrunc N) (hv_eq v)).symm⟩

private theorem fsc_completion_cauchy {N : ℕ} {Y : ℂ → StoredRayTuple ℂ}
    {phys norm : ℂ → RayTuple K5Chart}
    (h : IsFiniteStoredCauchySection N Y norm) :
    IsFiniteStoredCauchySection N Y
      (fun ε => normalizedTractorCompletion (Y ε) (phys ε) (norm ε)) := by
  unfold IsFiniteStoredCauchySection at h ⊢
  rcases hp0 : phys 0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases hn0 : norm 0 with ⟨U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, Y₀, T₀⟩
  rw [hn0] at h
  dsimp only
  rw [hp0, hn0]
  dsimp only [normalizedTractorCompletion]
  intro i j z hz q
  have hfun : (fun ε => match normalizedTractorCompletion (Y ε) (phys ε) (norm ε) with
      | (_, _, φ, _, _, _, _, _, _, _, _) => Y ε (.cauchy j q) (φ i j z)) =
      (fun ε => match norm ε with
      | (_, _, φ, _, _, _, _, _, _, _, _) => Y ε (.cauchy j q) (φ i j z)) := funext fun ε => by
    rcases phys ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    rcases norm ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    rfl
  exact (congrArg (jetTrunc N) hfun).trans (h i j z hz q)

private theorem fsc_completion_center {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {phys norm : RayTuple K5Chart} (h : IsActualCentralStorage D Y norm) :
    IsActualCentralStorage D Y (normalizedTractorCompletion Y phys norm) := by
  rcases phys with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases norm with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  exact h

private theorem fsc_completion_ev {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {g : MetricField} {phys norm : RayTuple K5Chart}
    (h : IsPrescribedMoser P (generationRayForms phys) D Y ∧
      IsLaunchChartNormalization P D Y phys norm ∧
      IsPrescribedAuxiliaryMetric D Y g ∧
      IsStoredRayGeometry D Y norm ∧
      IsLaunchFreshStoredOptics P D Y norm g ∧
      IsActualCentralStorage D Y norm ∧
      IsPushedForwardSkies D Y phys norm ∧
      IsConjugateNormalizedOverlaps D Y phys norm ∧
      CentralDirectionStorage Y ∧
      CentralHitTimeStorage D Y) :
    IsPrescribedMoser P (generationRayForms phys) D Y ∧
      IsLaunchChartNormalization P D Y phys (normalizedTractorCompletion Y phys norm) ∧
      IsPrescribedAuxiliaryMetric D Y g ∧
      IsStoredRayGeometry D Y (normalizedTractorCompletion Y phys norm) ∧
      IsLaunchFreshStoredOptics P D Y (normalizedTractorCompletion Y phys norm) g ∧
      IsActualCentralStorage D Y (normalizedTractorCompletion Y phys norm) ∧
      IsPushedForwardSkies D Y phys (normalizedTractorCompletion Y phys norm) ∧
      IsConjugateNormalizedOverlaps D Y phys (normalizedTractorCompletion Y phys norm) ∧
      CentralDirectionStorage Y ∧
      CentralHitTimeStorage D Y := by
  rcases phys with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases norm with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  exact h

private theorem fsc_prolongation_witness
    (hProp54 : T_5_4_normal_tractor_prolongation_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (hJointMet : T_6_3_launch_joint_finite_metric_from_storage)
    (hGermTaylor : T_6_3_amplitude_metric_entry_germ_eq_of_taylor)
    (hCoeffRec : T_a_3_coeff_records_complex)
    (hUniq : T_a_4_formal_marked_normal_uniqueness)
    (hRing : T_6_jet_trunc_ring_hom)
    (hRem : T_6_jet_trunc_of_remainder)
    (hCoeffTrunc : T_6_jet_coeff_trunc_formula)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {N : ℕ} {p : GenerationParam k}
    {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    {normalized : ℂ → RayTuple K5Chart} {Y : ℂ → StoredRayTuple ℂ}
    (hP : IsGenerationPresentation P)
    (hBuf : HasCommonSkyBuffer (F.domain N p))
    (hFinMet : IsFiniteGenerationMetric N (a.label p) (a.input p) (F.formalMetric N p))
    (hLraw : L.toRawSourceOpticalLift = (E.readout N p).lift)
    (hPtLe : (F.domain N p).pointRadius ≤ (E.readout N p).pointRadius)
    (hDirLe : (F.domain N p).directionRadius ≤ (E.readout N p).directionRadius)
    (hTrans : IsFinitePhysicalRayTransport P (a.label p) (E.stage N p) (F.domain N p) L A
      (E.readout N p))
    (hRehit : IsFiniteRehitOpticalComparison (E.stage N p) L Y normalized)
    (hCauchy : IsFiniteStoredCauchySection N Y normalized)
    (hCenter0 : IsActualCentralStorage (F.domain N p) (Y 0) (normalized 0))
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 (F.domain N p)
      (fun _ => Y) s)
    (hEv : ∀ᶠ ε in 𝓝 (0 : ℂ),
      let physical := generationPhysicalRay P (a.label p) L A
      IsPrescribedMoser P (generationRayForms (physical ε)) (F.domain N p) (Y ε) ∧
      IsLaunchChartNormalization P (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
      IsPrescribedAuxiliaryMetric (F.domain N p) (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry (F.domain N p) (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P (F.domain N p) (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage (F.domain N p) (Y ε) (normalized ε) ∧
      IsPushedForwardSkies (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
      IsConjugateNormalizedOverlaps (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
      CentralDirectionStorage (Y ε) ∧
      CentralHitTimeStorage (F.domain N p) (Y ε))
    (hMatTay : ∀ i j d,
      ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ ε in 𝓝 (0 : ℂ),
          ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
        MvPowerSeries.coeff d (F.formalMetric N p i j) =
          jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j)))
    (hFX : ∀ s x, x ∈ (F.domain N p).core s → F.X N p s x = jetTrunc N (fun ε => Y ε s x))
    (hEvalFlat0 : ∀ᶠ x in 𝓝 (0 : MPt), storedEval (Y 0) true x = x) :
    IsFiniteSixComponentProlongationWitness P a E F N p L A
      (fun ε => normalizedTractorCompletion (Y ε) (generationPhysicalRay P (a.label p) L A ε)
        (normalized ε)) Y := by
  let D := F.domain N p
  let Λ := a.label p
  let physical := generationPhysicalRay P Λ L A
  let normalized' : ℂ → RayTuple K5Chart := fun ε =>
    normalizedTractorCompletion (Y ε) (physical ε) (normalized ε)
  let g_aux : ℂ → MetricField := fun ε => generationAuxMetric (Y ε) (L.metric ε)
  let σ : ℂ → MPt → ℂ := fun ε => Y ε (.density false)
  let χ : ℂ → MPt → MPt := fun ε => storedEval (Y ε) true
  -- Step 1: Verify slots 1-6 invariance under `normalizedTractorCompletion`
  have hRehit' : IsFiniteRehitOpticalComparison (E.stage N p) L Y normalized' :=
    fsc_completion_rehit hRehit
  have hCauchy' : IsFiniteStoredCauchySection N Y normalized' :=
    fsc_completion_cauchy hCauchy
  have hCenter0' : IsActualCentralStorage D (Y 0) (normalized' 0) :=
    fsc_completion_center hCenter0
  have hEv' : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (physical ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (physical ε) (normalized' ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry D (Y ε) (normalized' ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (normalized' ε) (L.metric ε) ∧
      IsActualCentralStorage D (Y ε) (normalized' ε) ∧
      IsPushedForwardSkies D (Y ε) (physical ε) (normalized' ε) ∧
      IsConjugateNormalizedOverlaps D (Y ε) (physical ε) (normalized' ε) ∧
      CentralDirectionStorage (Y ε) ∧
      CentralHitTimeStorage D (Y ε) :=
    hEv.mono fun ε hε => fsc_completion_ev hε
  -- Step 2: True rank-6 bundle completion on slots 7-11
  have hIdem : ∀ ε, normalized' ε = normalizedTractorCompletion (Y ε) (physical ε) (normalized' ε) :=
    fun ε => fsc_completion_idem (Y ε) (physical ε) (normalized ε)
  have hBundle : ∀ ε : ℂ, match normalized' ε with
      | (_, _, _, _, _, _, _, H_norm, I_norm, Y_norm, _) =>
        ∀ i, ∀ z ∈ D.chart i,
          H_norm i z = trFormMatAt FixedTangent.metric ∧
          I_norm i z = trI (ε * Λ) ∧
          Y_norm i z = trX ∧
          bundleForm (H_norm i z) (I_norm i z) (I_norm i z) = -(ε * Λ) / 3 ∧
          bundleForm (H_norm i z) (I_norm i z) (Y_norm i z) = 1 ∧
          bundleForm (H_norm i z) (Y_norm i z) (Y_norm i z) = 0 ∧
          bundleForm (H_norm i z) (I_norm i z) (I_norm i z) *
            bundleForm (H_norm i z) (Y_norm i z) (Y_norm i z) -
            bundleForm (H_norm i z) (I_norm i z) (Y_norm i z) *
            bundleForm (H_norm i z) (Y_norm i z) (I_norm i z) = -1 := by
    intro ε
    dsimp only [normalized', normalizedTractorCompletion, physical, generationPhysicalRay,
      generationRayTupleWithFrame]
    rcases normalized ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    intro i z _
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · change bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) (trI (ε * Λ)) = _
      unfold trI; rw [fsc_bundleForm_trVec]; ring
    · change bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) trX = 1
      unfold trI trX; rw [fsc_bundleForm_trVec]; ring
    · change bundleForm (trFormMatAt FixedTangent.metric) trX trX = 0
      unfold trX; rw [fsc_bundleForm_trVec]; ring
    · change bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) (trI (ε * Λ)) *
        bundleForm (trFormMatAt FixedTangent.metric) trX trX -
        bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) trX *
        bundleForm (trFormMatAt FixedTangent.metric) trX (trI (ε * Λ)) = -1
      unfold trI trX; simp only [fsc_bundleForm_trVec]; ring
  have hBundleTrans : ∀ i, ∀ z ∈ (E.stage N p).chart i, ∀ q : Fin 6,
      jetTrunc N (fun ε => match (E.readout N p).lift.raw ε with
        | (_, _, _, _, _, _, _, _, I_src, _, _) => ((L.bundleToPhysical ε i z).mulVec (I_src i z)) q) =
        jetTrunc N (fun ε => match physical ε with
          | (_, _, _, _, _, _, _, _, I_phys, _, _) => I_phys i (L.chartToPhysical ε i z) q) ∧
      jetTrunc N (fun ε => match physical ε with
        | (_, _, _, _, _, _, _, _, I_phys, _, _) => I_phys i (L.chartToPhysical ε i z) q) =
        jetTrunc N (fun ε => match normalized' ε with
          | (_, _, _, _, _, _, _, _, I_norm, _, _) =>
            I_norm i (storedMoser (Y ε) i true (L.chartToPhysical ε i z)) q) := by
    intro i z hz q
    have htr := ((hTrans.2.2.2.2.2 i z hz).2.2.2.2.2.2.2.2.2.2.2.2 q).2.1
    rw [hLraw] at htr
    constructor
    · exact htr
    · refine congrArg (jetTrunc N) (funext fun ε => ?_)
      dsimp only [normalized', normalizedTractorCompletion, physical, generationPhysicalRay,
        generationRayTupleWithFrame]
      rcases normalized ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      rfl
  -- Step 3: Joint analyticity of `L.metric`, formal-to-actual Einstein, free records, and flat `ε = 0`
  have hLaunchTr : IsLaunchFiniteMetricTransport N P Λ D L A :=
    ⟨hTrans.1, hTrans.2.1, hTrans.2.2.1⟩
  have holL : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0, 0) :=
    hJointMet P hP Y normalized hBuf hLaunchTr hCenter0 hAn
      (hEv.mono fun ε h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
  have hHF0 : IsHitFlowData (L.metric 0) (A.frame 0) (A.geodesic 0)
      A.ambientRadius A.chartRadius A.velocityBound A.timeRadius := hTrans.1.self_of_nhds.1
  have hAmbPos : 0 < A.ambientRadius := hHF0.1.trans hHF0.2.2.1
  have hL00 : L.metric 0 0 = FixedTangent.metric := by
    have hRF := hHF0.2.2.2.2.2.1
    have h1 := (hRF.2 0 (Metric.mem_ball_self hHF0.1)).2.1
    rw [hRF.1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1
  have symmL : ∀ᶠ u : ℂ × Point in 𝓝 ((0 : ℂ), (0 : Point)),
      ∀ i j, L.metric u.1 u.2 i j = L.metric u.1 u.2 j i := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ x ∈ Metric.ball (0 : Point) A.ambientRadius,
        ∀ i j, L.metric ε x i j = L.metric ε x j i :=
      hTrans.1.mono fun ε hε x hx => (hε.1.2.2.2.2.1 x (mem_ball_zero_iff.mp hx)).2.1
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h1
    refine Metric.eventually_nhds_iff.mpr ⟨min δ A.ambientRadius, lt_min hδ hAmbPos, fun {u} hu => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hu
    exact hball (hu.1.trans_le (min_le_left _ _)) u.2
      (mem_ball_zero_iff.mpr (by simpa [dist_zero_right] using hu.2.trans_le (min_le_right _ _)))
  have hFM_eq : F.formalMetric N p = fsc_finiteSpatialMetricTaylor N L.metric := by
    funext i j; apply MvPowerSeries.ext; intro d
    obtain ⟨H, hHev, hcoeff⟩ := hMatTay i j d
    rw [hcoeff]
    apply fsc_jetTrunc_congr_germ N
    filter_upwards [hHev] with ε ⟨hA, hH⟩
    rw [hH, fsc_spatialTaylorSlice_at_analytic (hA i j)]
    rfl
  have hFinSpa : IsFiniteGenerationMetric N Λ (a.input p) (fsc_finiteSpatialMetricTaylor N L.metric) := by
    rwa [← hFM_eq]
  obtain ⟨hEinL, hRecL, hLFlat0⟩ :=
    fsc_formal_to_actual_einstein_records_flat0 hRing hRem hGermTaylor hCoeffRec hUniq jetCalc
      holL symmL hL00 hFinSpa
  -- Step 4: Joint analyticity of `σ`, `χ`, `h_pb`, `g_aux` and flat `ε = 0` auxiliary metric
  obtain ⟨hPtPos, _, _, _, _, _, _, hCorePt, _, _, hBufS⟩ := hBuf
  have hσ_an0 : AnalyticAt ℂ (fun u : ℂ × MPt => σ u.1 u.2) (0, 0) := by
    have hcore : (0 : MPt) ∈ D.parent (.density false) :=
      (hBufS (.density false)).2.2.1 ((hCorePt (0 : MPt) (Metric.mem_ball_self hPtPos)).2.1 false)
    have hcomp := hAn (.density false) ((0 : GenerationParam 0), (0 : ℂ), (0 : MPt))
      ⟨Set.mem_univ _, Metric.mem_closedBall_self le_rfl, hcore⟩
    exact AnalyticAt.comp_of_eq
      (g := fun v : GenerationParam 0 × ℂ × MPt => Y v.2.1 (.density false) v.2.2)
      (f := fun u : ℂ × MPt => ((0 : GenerationParam 0), u.1, u.2))
      hcomp (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)) rfl
  have hχ_an0 : AnalyticAt ℂ (fun u : ℂ × MPt => χ u.1 u.2) (0, 0) := by
    refine AnalyticAt.pi fun s => ?_
    have hcore : (0 : MPt) ∈ D.parent (.evaluation true s) :=
      (hBufS (.evaluation true s)).2.2.1 ((hCorePt (0 : MPt) (Metric.mem_ball_self hPtPos)).1 true s)
    have hcomp := hAn (.evaluation true s) ((0 : GenerationParam 0), (0 : ℂ), (0 : MPt))
      ⟨Set.mem_univ _, Metric.mem_closedBall_self le_rfl, hcore⟩
    exact AnalyticAt.comp_of_eq
      (g := fun v : GenerationParam 0 × ℂ × MPt => Y v.2.1 (.evaluation true s) v.2.2)
      (f := fun u : ℂ × MPt => ((0 : GenerationParam 0), u.1, u.2))
      hcomp (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)) rfl
  have hχ00 : χ 0 0 = 0 := by
    rcases h0 : normalized 0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    have hC0 := hCenter0
    rw [h0] at hC0
    exact hC0.2.1
  have hσ0_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), σ ε 0 = 1 := by
    filter_upwards [hEv] with ε hε
    have hLCN : IsLaunchChartNormalization P D (Y ε) (physical ε) (normalized ε) := hε.2.1
    rcases hp : physical ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    rcases hn : normalized ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    rw [hp, hn] at hLCN
    exact (hLCN.2.2 0 (Metric.mem_ball_self hPtPos)).2.2.2.1 rfl
  have hσ00 : σ 0 0 = 1 := hσ0_ev.self_of_nhds
  -- `pullback (χ 0) (L.metric 0) =ᶠ[𝓝 0] FixedTangent.metric`
  have hpb0_flat : pullback (χ 0) (L.metric 0) =ᶠ[𝓝 (0 : MPt)] fun _ => FixedTangent.metric := by
    have hJ1 : ∀ᶠ x in 𝓝 (0 : MPt), jacobian (χ 0) x = 1 := by
      filter_upwards [hEvalFlat0.eventually_nhds] with x hx
      have hx' : χ 0 =ᶠ[𝓝 x] id := hx
      have hfd : fderiv ℂ (χ 0) x = ContinuousLinearMap.id ℂ MPt :=
        hx'.fderiv_eq.trans (hasFDerivAt_id x).fderiv
      unfold jacobian
      rw [hfd]
      exact LinearMap.toMatrix'_id
    have hχ0_an : AnalyticAt ℂ (χ 0) 0 :=
      AnalyticAt.comp_of_eq (g := fun u : ℂ × MPt => χ u.1 u.2) (f := fun x : MPt => ((0 : ℂ), x))
        hχ_an0 (analyticAt_const.prod analyticAt_id) rfl
    have hχ_tend : Tendsto (χ 0) (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
      simpa only [hχ00] using hχ0_an.continuousAt.tendsto
    filter_upwards [hJ1, hχ_tend.eventually hLFlat0] with x hJx hLx
    unfold pullback
    rw [hJx, hLx, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  -- Deduce `σ 0 =ᶠ[𝓝 0] 1` from `IsPrescribedAuxiliaryMetric` at `ε = 0`
  have hσ0_flat : ∀ᶠ x in 𝓝 (0 : MPt), σ 0 x = 1 := by
    have hPAM0 : IsPrescribedAuxiliaryMetric D (Y 0) (L.metric 0) := hEv.self_of_nhds.2.2.1
    have hsq : ∀ᶠ x in 𝓝 (0 : MPt), σ 0 x ^ 2 = 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : MPt) hPtPos, hpb0_flat] with x hx hpbx
      obtain ⟨hdetA, htr4, _⟩ := hPAM0 x hx
      have hgax : generationAuxMetric (Y 0) (L.metric 0) x = (σ 0 x ^ 2) • FixedTangent.metric := by
        unfold generationAuxMetric; rw [hpbx]
      have hσ2ne : σ 0 x ^ 2 ≠ 0 := by
        intro hz
        rw [hgax, hz, zero_smul, Matrix.det_zero] at hdetA
        exact hdetA rfl
      have hinv_eq : (generationAuxMetric (Y 0) (L.metric 0) x)⁻¹ =
          (σ 0 x ^ 2)⁻¹ • FixedTangent.metric := by
        rw [hgax, fsc_smul_matrix_inv hσ2ne
          (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero,
          Matrix.inv_eq_right_inv FixedTangent.metric_mul_self]
      rw [hinv_eq] at htr4
      have hsum4 : (∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
          ((σ 0 x ^ 2)⁻¹ • FixedTangent.metric) i j) = (σ 0 x ^ 2)⁻¹ * 4 := by
        have htr_m : (∑ i : Index, ∑ j : Index, FixedTangent.metric i j * FixedTangent.metric i j) = 4 := by
          have hrow : ∀ i : Index, (∑ j : Index, FixedTangent.metric i j * FixedTangent.metric i j) = 1 := by
            intro i
            have h1 := congrFun (congrFun FixedTangent.metric_mul_self i) i
            rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
            rw [← h1]
            exact Finset.sum_congr rfl fun j _ => by rw [FixedTangent.metric_symmetric i j]
          simp [hrow]
        calc (∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
              ((σ 0 x ^ 2)⁻¹ • FixedTangent.metric) i j)
            = (σ 0 x ^ 2)⁻¹ * ∑ i : Index, ∑ j : Index,
                FixedTangent.metric i j * FixedTangent.metric i j := by
              simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = (σ 0 x ^ 2)⁻¹ * 4 := by rw [htr_m]
      rw [hsum4] at htr4
      have hinv1 : (σ 0 x ^ 2)⁻¹ = 1 := by
        have h4 : (4 : ℂ) ≠ 0 := by norm_num
        exact mul_right_cancel₀ h4 (htr4.trans (one_mul 4).symm)
      simpa only [inv_inv, inv_one] using congrArg Inv.inv hinv1
    have hσ0_an : AnalyticAt ℂ (σ 0) 0 :=
      AnalyticAt.comp_of_eq (g := fun u : ℂ × MPt => σ u.1 u.2) (f := fun x : MPt => ((0 : ℂ), x))
        hσ_an0 (analyticAt_const.prod analyticAt_id) rfl
    have hσ0_cont : ContinuousAt (σ 0) 0 := hσ0_an.continuousAt
    filter_upwards [hsq,
      hσ0_cont.eventually (by rw [hσ00]; exact Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1))]
      with x hx2 hball
    have hfac : (σ 0 x - 1) * (σ 0 x + 1) = 0 := by linear_combination hx2
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · exact sub_eq_zero.mp h1
    · exfalso
      have heq : σ 0 x = -1 := eq_neg_of_add_eq_zero_left hm1
      rw [heq, dist_eq_norm] at hball
      have h2 : ‖(-1 : ℂ) - 1‖ = 2 := by
        rw [show (-1 : ℂ) - 1 = (-2 : ℂ) by ring, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith
  have hgaux0_flat : ∀ᶠ x in 𝓝 (0 : MPt), g_aux 0 x = FixedTangent.metric := by
    filter_upwards [hpb0_flat, hσ0_flat] with x hpbx hσx
    change σ 0 x ^ 2 • pullback (χ 0) (L.metric 0) x = FixedTangent.metric
    rw [hpbx, hσx, one_pow, one_smul]
  -- Step 5: Joint analyticity of `h_pb` and `g_aux` at `(0, 0)` and choice of common ball `ball 0 rSec`
  let h_pb : ℂ → MetricField := fun ε => pullback (χ ε) (L.metric ε)
  have hJ_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => jacobian (χ u.1) u.2 a₁ b₁) (0, 0) :=
    fun a₁ b₁ => by
      have h1 : AnalyticAt ℂ (fun u : ℂ × MPt => coordinatePartial b₁ (fun z : ℂ × MPt => χ z.1 z.2 a₁) u) (0, 0) :=
        analyticAt_coordinatePartial (analyticAt_pi_iff.mp hχ_an0 a₁) b₁
      apply h1.congr
      filter_upwards [hχ_an0.eventually_analyticAt] with u hu
      have hslice : AnalyticAt ℂ (fun y => χ u.1 y a₁) u.2 :=
        fsc_analyticAt_spatial_slice (analyticAt_pi_iff.mp hu a₁)
      have hχslice : DifferentiableAt ℂ (χ u.1) u.2 :=
        (hu.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
      change coordPartial b₁ (fun y => χ u.1 y a₁) u.2 = jacobian (χ u.1) u.2 a₁ b₁
      unfold jacobian
      rw [ActualSpinTaylor.coordPartial_eq_fderiv _ u.2 hslice.differentiableAt b₁,
        LinearMap.toMatrix'_apply]
      have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a₁).hasFDerivAt.comp
        u.2 hχslice.hasFDerivAt
      exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single b₁ 1)) hp.fderiv
  have hLχ_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => L.metric u.1 (χ u.1 u.2) a₁ b₁) (0, 0) :=
    fun a₁ b₁ => AnalyticAt.comp_of_eq (holL a₁ b₁) (analyticAt_fst.prod hχ_an0)
      (Prod.ext rfl hχ00)
  have hpb_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => h_pb u.1 u.2 a₁ b₁) (0, 0) :=
    fun a₁ b₁ => by
      have hdef : (fun u : ℂ × MPt => h_pb u.1 u.2 a₁ b₁) =
          fun u => ∑ j : Index, ∑ k : Index,
            (jacobian (χ u.1) u.2 j a₁ * L.metric u.1 (χ u.1 u.2) j k) * jacobian (χ u.1) u.2 k b₁ :=
        funext fun u => ActualRicciCoordinateNaturality.pullback_entry (χ u.1) (L.metric u.1) u.2 a₁ b₁
      rw [hdef]
      exact Finset.analyticAt_fun_sum Finset.univ fun j _ =>
        Finset.analyticAt_fun_sum Finset.univ fun k _ =>
          ((hJ_an0 j a₁).fun_mul (hLχ_an0 j k)).fun_mul (hJ_an0 k b₁)
  have hgaux_an0 : ∀ a₁ b₁, AnalyticAt ℂ (fun u : ℂ × MPt => g_aux u.1 u.2 a₁ b₁) (0, 0) :=
    fun a₁ b₁ => (hσ_an0.pow 2).fun_mul (hpb_an0 a₁ b₁)
  have hpb00 : h_pb 0 0 = FixedTangent.metric := hpb0_flat.self_of_nhds
  have hpb00_det : (h_pb 0 0).det ≠ 0 := by
    rw [hpb00]; exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  have hgaux00_det : (g_aux 0 0).det ≠ 0 := by
    rw [hgaux0_flat.self_of_nhds]
    exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  -- Collect a uniform polydisc `ball (0 : ℂ) δ_ε ×ˢ ball (0 : MPt) rSec`
  have hχ_tend00 : Tendsto (fun u : ℂ × MPt => (u.1, χ u.1 u.2))
      (𝓝 ((0 : ℂ), (0 : MPt))) (𝓝 ((0 : ℂ), (0 : MPt))) := by
    simpa only [hχ00] using (analyticAt_fst.prod hχ_an0).continuousAt.tendsto
  have hbox_ev : ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
      AnalyticAt ℂ (fun z : ℂ × MPt => σ z.1 z.2) u ∧
      AnalyticAt ℂ (fun z : ℂ × MPt => χ z.1 z.2) u ∧
      (∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × MPt => L.metric z.1 z.2 a₁ b₁) u) ∧
      (∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × MPt => L.metric z.1 z.2 a₁ b₁) (u.1, χ u.1 u.2)) ∧
      (∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × MPt => h_pb z.1 z.2 a₁ b₁) u) ∧
      (∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × MPt => g_aux z.1 z.2 a₁ b₁) u) ∧
      σ u.1 u.2 ≠ 0 ∧ (h_pb u.1 u.2).det ≠ 0 ∧ (g_aux u.1 u.2).det ≠ 0 ∧
      (L.metric u.1 u.2).det ≠ 0 ∧ (L.metric u.1 (χ u.1 u.2)).det ≠ 0 ∧
      (∀ a₁ b₁, L.metric u.1 u.2 a₁ b₁ = L.metric u.1 u.2 b₁ a₁) ∧
      (∀ a₁ b₁, L.metric u.1 (χ u.1 u.2) a₁ b₁ = L.metric u.1 (χ u.1 u.2) b₁ a₁) := by
    have hLdet0 : (L.metric 0 0).det ≠ 0 := by
      rw [hL00]; exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
    have hLdet_ev : ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), (L.metric u.1 u.2).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det (fun z : ℂ × MPt => L.metric z.1 z.2) holL).continuousAt.eventually_ne
        hLdet0
    have hLall : ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
        ∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × MPt => L.metric z.1 z.2 a₁ b₁) u :=
      Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ => (holL a₁ b₁).eventually_analyticAt
    have hpball : ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
        ∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × MPt => h_pb z.1 z.2 a₁ b₁) u :=
      Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ => (hpb_an0 a₁ b₁).eventually_analyticAt
    have hgauxall : ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
        ∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × MPt => g_aux z.1 z.2 a₁ b₁) u :=
      Filter.eventually_all.mpr fun a₁ => Filter.eventually_all.mpr fun b₁ => (hgaux_an0 a₁ b₁).eventually_analyticAt
    filter_upwards [hσ_an0.eventually_analyticAt, hχ_an0.eventually_analyticAt, hLall,
      hχ_tend00.eventually hLall, hpball, hgauxall,
      hσ_an0.continuousAt.eventually_ne (by rw [hσ00]; exact one_ne_zero),
      (AnalyticMatrixInverse.analyticAt_det (fun z : ℂ × MPt => h_pb z.1 z.2) hpb_an0).continuousAt.eventually_ne hpb00_det,
      (AnalyticMatrixInverse.analyticAt_det (fun z : ℂ × MPt => g_aux z.1 z.2) hgaux_an0).continuousAt.eventually_ne hgaux00_det,
      hLdet_ev, hχ_tend00.eventually hLdet_ev, symmL, hχ_tend00.eventually symmL] with
      u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  obtain ⟨rBox, hrBox, hBox⟩ := Metric.eventually_nhds_iff.mp hbox_ev
  obtain ⟨rEin, hrEin, hEinBall⟩ := Metric.eventually_nhds_iff.mp hEinL
  obtain ⟨rF, hrF, hFBall⟩ := Metric.eventually_nhds_iff.mp
    (hEvalFlat0.and (hLFlat0.and (hσ0_flat.and hgaux0_flat)))
  let rSec : ℝ := min (D.pointRadius / 2) (min (rBox / 2) (min (rEin / 2) (rF / 2)))
  have hrSec_pos : 0 < rSec :=
    lt_min (half_pos hPtPos) (lt_min (half_pos hrBox) (lt_min (half_pos hrEin) (half_pos hrF)))
  have hrSec_pt : rSec ≤ D.pointRadius := (min_le_left _ _).trans (half_le_self hPtPos.le)
  have hrSec_box : rSec < rBox :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrBox)
  have hrSec_ein : rSec < rEin :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hrEin)
  have hrSec_F : rSec < rF :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hrF)
  have hBoxAt : ∀ ε ∈ Metric.ball (0 : ℂ) rBox, ∀ x ∈ Metric.ball (0 : MPt) rSec,
      AnalyticAt ℂ (fun z : ℂ × MPt => σ z.1 z.2) (ε, x) ∧
      AnalyticAt ℂ (fun z : ℂ × MPt => χ z.1 z.2) (ε, x) ∧
      (∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × MPt => L.metric z.1 z.2 a₁ b₁) (ε, x)) ∧
      (∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × MPt => L.metric z.1 z.2 a₁ b₁) (ε, χ ε x)) ∧
      (∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × MPt => h_pb z.1 z.2 a₁ b₁) (ε, x)) ∧
      (∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × MPt => g_aux z.1 z.2 a₁ b₁) (ε, x)) ∧
      σ ε x ≠ 0 ∧ (h_pb ε x).det ≠ 0 ∧ (g_aux ε x).det ≠ 0 ∧
      (L.metric ε x).det ≠ 0 ∧ (L.metric ε (χ ε x)).det ≠ 0 ∧
      (∀ a₁ b₁, L.metric ε x a₁ b₁ = L.metric ε x b₁ a₁) ∧
      (∀ a₁ b₁, L.metric ε (χ ε x) a₁ b₁ = L.metric ε (χ ε x) b₁ a₁) := fun ε hε x hx =>
    hBox (y := (ε, x)) (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hε, by simpa [dist_zero_right] using (mem_ball_zero_iff.mp hx).trans hrSec_box⟩)
  have hFlatAt : ∀ x ∈ Metric.ball (0 : MPt) rSec,
      χ 0 x = x ∧ L.metric 0 x = FixedTangent.metric ∧ σ 0 x = 1 ∧ g_aux 0 x = FixedTangent.metric :=
    fun x hx => hFBall (y := x) (by simpa [dist_zero_right] using (mem_ball_zero_iff.mp hx).trans hrSec_F)
  -- Step 6: Pullback Einstein & trace-free Hessian-Schouten vanishing on `ball 0 rSec`
  have hsym_pb : ∀ x ∈ Metric.ball (0 : MPt) rSec, ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), x),
      ∀ a₁ b₁, h_pb u.1 u.2 a₁ b₁ = h_pb u.1 u.2 b₁ a₁ := fun x hx => by
    have hmem : Metric.ball (0 : ℂ) rBox ×ˢ Metric.ball (0 : MPt) rSec ∈ 𝓝 ((0 : ℂ), x) :=
      (isOpen_ball.prod isOpen_ball).mem_nhds ⟨Metric.mem_ball_self hrBox, hx⟩
    filter_upwards [hmem] with u hu
    exact ActualNonlinearMetricPullback.pullback_symmetric_at (χ u.1) (L.metric u.1) u.2
      (hBoxAt u.1 hu.1 u.2 hu.2).2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_gaux : ∀ x ∈ Metric.ball (0 : MPt) rSec, ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), x),
      ∀ a₁ b₁, g_aux u.1 u.2 a₁ b₁ = g_aux u.1 u.2 b₁ a₁ := fun x hx =>
    (hsym_pb x hx).mono fun u hu a₁ b₁ => by
      change σ u.1 u.2 ^ 2 * h_pb u.1 u.2 a₁ b₁ = σ u.1 u.2 ^ 2 * h_pb u.1 u.2 b₁ a₁
      rw [hu a₁ b₁]
  have hEinPb : ∀ x ∈ Metric.ball (0 : MPt) rSec, ∀ b c : Index,
      jetTrunc N (fun ε => generationRicci (h_pb ε) x b c) =
        jetTrunc N (fun ε => (ε * Λ) * h_pb ε x b c) := by
    intro x hx b c
    have hxB0 := hBoxAt 0 (Metric.mem_ball_self hrBox) x hx
    have hχ0x : χ 0 x = x := (hFlatAt x hx).1
    have hdiff_res : ∀ j k : Index,
        jetTrunc N (fun ε => generationRicci (L.metric ε) (χ ε x) j k -
          (ε * Λ) * L.metric ε (χ ε x) j k) = 0 := by
      intro j k
      have hH_an : AnalyticAt ℂ (fun u : ℂ × MPt =>
          generationRicci (L.metric u.1) u.2 j k - (u.1 * Λ) * L.metric u.1 u.2 j k) (0, χ 0 x) := by
        rw [hχ0x]
        exact (fsc_gfJointRicci L.metric (0, x) hxB0.2.2.1 hxB0.2.2.2.2.2.2.2.2.2.1 j k).fun_sub
          ((analyticAt_fst.fun_mul analyticAt_const).fun_mul (hxB0.2.2.1 j k))
      have hχx_an : ∀ a₁ : Index, AnalyticAt ℂ (fun ε => χ ε x a₁) 0 := fun a₁ =>
        fsc_analyticAt_param_slice (analyticAt_pi_iff.mp hxB0.2.1 a₁)
      have hHzero : ∀ᶠ y in 𝓝 (χ 0 x),
          jetTrunc N (fun ε => generationRicci (L.metric ε) y j k - (ε * Λ) * L.metric ε y j k) = 0 := by
        rw [hχ0x]
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        have hyB := hBoxAt 0 (Metric.mem_ball_self hrBox) y hy
        have h1 : AnalyticAt ℂ (fun ε => generationRicci (L.metric ε) y j k) 0 :=
          fsc_analyticAt_param_slice (fsc_gfJointRicci L.metric (0, y) hyB.2.2.1 hyB.2.2.2.2.2.2.2.2.2.1 j k)
        have h2 : AnalyticAt ℂ (fun ε => (ε * Λ) * L.metric ε y j k) 0 :=
          (analyticAt_id.fun_mul analyticAt_const).fun_mul (fsc_analyticAt_param_slice (hyB.2.2.1 j k))
        rw [jetCalc.1.2.2.2.2.2.2.2.2.1 N h1 h2,
          hEinBall (y := y) (by simpa [dist_zero_right] using (mem_ball_zero_iff.mp hy).trans hrSec_ein) j k,
          sub_self]
      exact jetCalc.2.1.2.2.2.2.2.2.2.1 N
        (fun u : ℂ × MPt => generationRicci (L.metric u.1) u.2 j k - (u.1 * Λ) * L.metric u.1 u.2 j k)
        (fun ε => χ ε x) hH_an hχx_an hHzero
    have hJx_an : ∀ j b' : Index, AnalyticAt ℂ (fun ε => jacobian (χ ε) x j b') 0 := fun j b' => by
      have hcp := analyticAt_coordinatePartial (analyticAt_pi_iff.mp hxB0.2.1 j) b'
      apply (fsc_analyticAt_param_slice hcp).congr
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrBox] with ε hε
      have hB := hBoxAt ε hε x hx
      have hslice : AnalyticAt ℂ (fun y => χ ε y j) x :=
        fsc_analyticAt_spatial_slice (analyticAt_pi_iff.mp hB.2.1 j)
      have hχs : DifferentiableAt ℂ (χ ε) x :=
        (hB.2.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
      change coordPartial b' (fun y => χ ε y j) x = jacobian (χ ε) x j b'
      unfold jacobian
      rw [ActualSpinTaylor.coordPartial_eq_fderiv _ x hslice.differentiableAt b',
        LinearMap.toMatrix'_apply]
      have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j).hasFDerivAt.comp
        x hχs.hasFDerivAt
      exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single b' 1)) hp.fderiv
    have hRdiff_ev : (fun ε => generationRicci (h_pb ε) x b c - (ε * Λ) * h_pb ε x b c) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ j : Index, ∑ k : Index,
          (jacobian (χ ε) x j b * jacobian (χ ε) x k c) *
            (generationRicci (L.metric ε) (χ ε x) j k - (ε * Λ) * L.metric ε (χ ε x) j k) := by
      have hnear_sym : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ y in 𝓝 (χ ε x),
          ∀ a₁ b₁, L.metric ε y a₁ b₁ = L.metric ε y b₁ a₁ := by
        have hopen : IsOpen (Metric.ball (0 : ℂ) rBox ×ˢ Metric.ball (0 : MPt) rBox) :=
          isOpen_ball.prod isOpen_ball
        have h0in : ((0 : ℂ), χ 0 x) ∈ Metric.ball (0 : ℂ) rBox ×ˢ Metric.ball (0 : MPt) rBox :=
          ⟨Metric.mem_ball_self hrBox, by rw [hχ0x]; exact Metric.ball_subset_ball hrSec_box.le hx⟩
        have hχx_an : AnalyticAt ℂ (fun ε : ℂ => χ ε x) 0 :=
          AnalyticAt.comp_of_eq (g := fun z : ℂ × MPt => χ z.1 z.2) (f := fun ε : ℂ => (ε, x))
            hxB0.2.1 (analyticAt_id.prod analyticAt_const) rfl
        have hχc : ContinuousAt (fun ε => (ε, χ ε x)) 0 :=
          continuousAt_id.prodMk hχx_an.continuousAt
        filter_upwards [hχc.eventually (hopen.mem_nhds h0in)] with ε hε
        filter_upwards [isOpen_ball.mem_nhds hε.2] with y hy
        exact (hBox (y := (ε, y)) (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hε.1, hy⟩)).2.2.2.2.2.2.2.2.2.2.2.1
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrBox, hnear_sym] with ε hε hsym_ε
      have hB := hBoxAt ε hε x hx
      have hχs : AnalyticAt ℂ (χ ε) x := hB.2.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have hLs : ∀ p q, AnalyticAt ℂ (fun y => L.metric ε y p q) (χ ε x) :=
        fun p q => fsc_analyticAt_spatial_slice (hB.2.2.2.1 p q)
      have hric := ActualRicciCoordinateNaturality.ricci_pullback (χ ε) (L.metric ε) x hχs hLs hsym_ε
        hB.2.2.2.2.2.2.2.1 b c
      have hpb_e := ActualRicciCoordinateNaturality.pullback_entry (χ ε) (L.metric ε) x b c
      change WaveMetricGeometry.ricci (h_pb ε) (ordinaryMetricInverse (h_pb ε)) x b c -
          (ε * Λ) * pullback (χ ε) (L.metric ε) x b c = _
      rw [hric, hpb_e, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change _ - (ε * Λ) * ((jacobian (χ ε) x j b * L.metric ε (χ ε x) j k) * jacobian (χ ε) x k c) = _
      unfold generationRicci
      ring
    have hL_an : AnalyticAt ℂ (fun ε => generationRicci (h_pb ε) x b c) 0 :=
      fsc_analyticAt_param_slice (fsc_gfJointRicci h_pb (0, x) hxB0.2.2.2.2.1 hxB0.2.2.2.2.2.2.2.1 b c)
    have hR_an : AnalyticAt ℂ (fun ε => (ε * Λ) * h_pb ε x b c) 0 :=
      (analyticAt_id.fun_mul analyticAt_const).fun_mul (fsc_analyticAt_param_slice (hxB0.2.2.2.2.1 b c))
    have hterm_an : ∀ j k : Index,
        AnalyticAt ℂ (fun ε => generationRicci (L.metric ε) (χ ε x) j k -
          (ε * Λ) * L.metric ε (χ ε x) j k) 0 := fun j k =>
      ((fsc_gfJointRicci L.metric (0, χ 0 x) hxB0.2.2.2.1 hxB0.2.2.2.2.2.2.2.2.2.2.1 j k).comp_of_eq
        (analyticAt_id.prod (hxB0.2.1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)) rfl).fun_sub
        ((analyticAt_id.fun_mul analyticAt_const).fun_mul
          ((hxB0.2.2.2.1 j k).comp_of_eq
            (analyticAt_id.prod (hxB0.2.1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)) rfl))
    have hzero : jetTrunc N (fun ε => generationRicci (h_pb ε) x b c - (ε * Λ) * h_pb ε x b c) = 0 := by
      rw [fsc_jetTrunc_congr_germ N hRdiff_ev]
      rw [jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun j _ =>
        Finset.analyticAt_fun_sum Finset.univ fun k _ => ((hJx_an j b).fun_mul (hJx_an k c)).fun_mul (hterm_an j k)]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun k _ =>
        ((hJx_an j b).fun_mul (hJx_an k c)).fun_mul (hterm_an j k)]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [jetCalc.1.2.2.2.2.2.2.1 N ((hJx_an j b).fun_mul (hJx_an k c)) (hterm_an j k),
        hdiff_res j k, mul_zero]
    rw [jetCalc.1.2.2.2.2.2.2.2.2.1 N hL_an hR_an] at hzero
    exact sub_eq_zero.mp hzero
  -- Trace-free Hessian-Schouten vanishing on `ball 0 rSec` via `T_5_4` clause (4)
  have hTFHS : ∀ x ∈ Metric.ball (0 : MPt) rSec, ∀ a₁ b₁ : Index,
      jetTrunc N (fun ε => normalTraceFreeHessianSchouten (g_aux ε) (σ ε) x a₁ b₁) = 0 := by
    intro x hx a₁ b₁
    have hxB0 := hBoxAt 0 (Metric.mem_ball_self hrBox) x hx
    have hinv_an : ∀ i j, AnalyticAt ℂ (fun ε => (h_pb ε x)⁻¹ i j) 0 := fun i j =>
      fsc_analyticAt_param_slice (GenericAnalyticGeodesic.analyticAt_inverse_component h_pb
        hxB0.2.2.2.2.1 hxB0.2.2.2.2.2.2.2.1 i j)
    have hric_an : ∀ i j, AnalyticAt ℂ (fun ε => generationRicci (h_pb ε) x i j) 0 := fun i j =>
      fsc_analyticAt_param_slice (fsc_gfJointRicci h_pb (0, x) hxB0.2.2.2.2.1 hxB0.2.2.2.2.2.2.2.1 i j)
    have hpb_an : ∀ i j, AnalyticAt ℂ (fun ε => h_pb ε x i j) 0 := fun i j =>
      fsc_analyticAt_param_slice (hxB0.2.2.2.2.1 i j)
    have hεΛ_an : AnalyticAt ℂ (fun ε : ℂ => ε * Λ) 0 := analyticAt_id.fun_mul analyticAt_const
    have hεΛ4_an : AnalyticAt ℂ (fun ε : ℂ => (ε * Λ) * 4) 0 := hεΛ_an.fun_mul analyticAt_const
    have htr_ein : jetTrunc N (fun ε => generationEinsteinTrace (h_pb ε) x) =
        jetTrunc N (fun ε => ε * Λ) := by
      have hsum_eq : jetTrunc N (fun ε => ∑ i : Index, ∑ j : Index,
          (h_pb ε x)⁻¹ i j * generationRicci (h_pb ε) x i j) =
          jetTrunc N (fun ε => (ε * Λ) * 4) := by
        have hstep1 : jetTrunc N (fun ε => ∑ i : Index, ∑ j : Index,
            (h_pb ε x)⁻¹ i j * generationRicci (h_pb ε) x i j) =
            jetTrunc N (fun ε => ∑ i : Index, ∑ j : Index,
              (h_pb ε x)⁻¹ i j * ((ε * Λ) * h_pb ε x i j)) := by
          rw [jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun i _ =>
            Finset.analyticAt_fun_sum Finset.univ fun j _ => (hinv_an i j).fun_mul (hric_an i j),
            jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun i _ =>
            Finset.analyticAt_fun_sum Finset.univ fun j _ =>
              (hinv_an i j).fun_mul (hεΛ_an.fun_mul (hpb_an i j))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun j _ => (hinv_an i j).fun_mul (hric_an i j),
            jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun j _ =>
              (hinv_an i j).fun_mul (hεΛ_an.fun_mul (hpb_an i j))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [jetCalc.1.2.2.2.2.2.2.1 N (hinv_an i j) (hric_an i j),
            jetCalc.1.2.2.2.2.2.2.1 N (hinv_an i j) (hεΛ_an.fun_mul (hpb_an i j)),
            hEinPb x hx i j]
        rw [hstep1]
        apply fsc_jetTrunc_congr_germ N
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrBox] with ε hε
        have hB := hBoxAt ε hε x hx
        have hmul1 : (h_pb ε x)⁻¹ * h_pb ε x = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.2.2.2.2.2.2.2.1)
        have hsymε : ∀ i j, h_pb ε x i j = h_pb ε x j i :=
          ActualNonlinearMetricPullback.pullback_symmetric_at (χ ε) (L.metric ε) x
            hB.2.2.2.2.2.2.2.2.2.2.2.2
        have htr : (∑ i : Index, ∑ j : Index, (h_pb ε x)⁻¹ i j * h_pb ε x i j) = 4 := by
          have hrow : ∀ i : Index, (∑ j : Index, (h_pb ε x)⁻¹ i j * h_pb ε x i j) = 1 := fun i => by
            have h1 := congrFun (congrFun hmul1 i) i
            rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
            rw [← h1]
            exact Finset.sum_congr rfl fun j _ => by rw [hsymε i j]
          simp [hrow]
        calc (∑ i : Index, ∑ j : Index, (h_pb ε x)⁻¹ i j * ((ε * Λ) * h_pb ε x i j))
            = (ε * Λ) * ∑ i : Index, ∑ j : Index, (h_pb ε x)⁻¹ i j * h_pb ε x i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (ε * Λ) * 4 := by rw [htr]
      unfold generationEinsteinTrace
      change jetTrunc N (fun ε => (∑ i : Index, ∑ j : Index,
        (h_pb ε x)⁻¹ i j * generationRicci (h_pb ε) x i j) / 4) = _
      have hnum_an : AnalyticAt ℂ (fun ε => ∑ i : Index, ∑ j : Index,
          (h_pb ε x)⁻¹ i j * generationRicci (h_pb ε) x i j) 0 :=
        Finset.analyticAt_fun_sum Finset.univ fun i _ =>
          Finset.analyticAt_fun_sum Finset.univ fun j _ => (hinv_an i j).fun_mul (hric_an i j)
      have hdiv_eq : ∀ f : ℂ → ℂ, (fun ε => f ε / (4 : ℂ)) = fun ε => f ε * (4 : ℂ)⁻¹ :=
        fun _ => funext fun _ => div_eq_mul_inv _ _
      rw [hdiv_eq, jetCalc.1.2.2.2.2.2.2.1 N hnum_an analyticAt_const, hsum_eq,
        ← jetCalc.1.2.2.2.2.2.2.1 N hεΛ4_an analyticAt_const]
      refine congrArg (jetTrunc N) (funext fun ε => ?_)
      have h4 : (4 : ℂ) * (4 : ℂ)⁻¹ = 1 := by norm_num
      rw [mul_assoc, h4, mul_one]
    have hTFS_pb : jetTrunc N (fun ε => generationTraceFreeSchouten (h_pb ε) x a₁ b₁) = 0 := by
      unfold generationTraceFreeSchouten
      have htr_an : AnalyticAt ℂ (fun ε => generationEinsteinTrace (h_pb ε) x) 0 :=
        (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
          Finset.analyticAt_fun_sum Finset.univ fun j _ => (hinv_an i j).fun_mul (hric_an i j)).div_const
      have h1 : (fun ε => (generationRicci (h_pb ε) x a₁ b₁ -
          generationEinsteinTrace (h_pb ε) x * h_pb ε x a₁ b₁) / 2) =
          fun ε => (generationRicci (h_pb ε) x a₁ b₁ -
            generationEinsteinTrace (h_pb ε) x * h_pb ε x a₁ b₁) * (2 : ℂ)⁻¹ :=
        funext fun _ => div_eq_mul_inv _ _
      rw [h1, jetCalc.1.2.2.2.2.2.2.1 N ((hric_an a₁ b₁).fun_sub (htr_an.fun_mul (hpb_an a₁ b₁)))
        analyticAt_const, jetCalc.1.2.2.2.2.2.2.2.2.1 N (hric_an a₁ b₁) (htr_an.fun_mul (hpb_an a₁ b₁)),
        jetCalc.1.2.2.2.2.2.2.1 N htr_an (hpb_an a₁ b₁), htr_ein,
        ← jetCalc.1.2.2.2.2.2.2.1 N hεΛ_an (hpb_an a₁ b₁),
        hEinPb x hx a₁ b₁, sub_self, zero_mul]
    -- Relate `normalTraceFreeHessianSchouten (g_aux ε) (σ ε)` to `generationTraceFreeSchouten (h_pb ε)` via `T_5_4` (4)
    have hrel : (fun ε => normalTraceFreeHessianSchouten (g_aux ε) (σ ε) x a₁ b₁) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => σ ε x * generationTraceFreeSchouten (h_pb ε) x a₁ b₁ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrBox] with ε hε
      have hB := hBoxAt ε hε x hx
      have h4 := hProp54.2.2.2.1 (g_aux ε) (σ ε) x
        (fun i j => fsc_analyticAt_spatial_slice (hB.2.2.2.2.2.1 i j))
        hB.2.2.2.2.2.2.2.2.1
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy i j => by
          have hBy := hBoxAt ε hε y hy
          change σ ε y ^ 2 * pullback (χ ε) (L.metric ε) y i j =
            σ ε y ^ 2 * pullback (χ ε) (L.metric ε) y j i
          rw [ActualNonlinearMetricPullback.pullback_symmetric_at (χ ε) (L.metric ε) y
            hBy.2.2.2.2.2.2.2.2.2.2.2.2])
        (fsc_analyticAt_spatial_slice hB.1) hB.2.2.2.2.2.2.1 a₁ b₁
      have hres_eq : normalRescaledMetric (g_aux ε) (fun y => (σ ε y)⁻¹) =ᶠ[𝓝 x] h_pb ε := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        have hσy : σ ε y ≠ 0 := (hBoxAt ε hε y hy).2.2.2.2.2.2.1
        ext i j
        change (σ ε y)⁻¹ ^ 2 * (σ ε y ^ 2 * h_pb ε y i j) = h_pb ε y i j
        field_simp [hσy]
      have hTFS_congr : generationTraceFreeSchouten (normalRescaledMetric (g_aux ε) (fun y => (σ ε y)⁻¹)) x a₁ b₁ =
          generationTraceFreeSchouten (h_pb ε) x a₁ b₁ := by
        unfold generationTraceFreeSchouten generationEinsteinTrace
        have hric_c : ∀ i j, generationRicci (normalRescaledMetric (g_aux ε) (fun y => (σ ε y)⁻¹)) x i j =
            generationRicci (h_pb ε) x i j := fun i j => jetCalc.2.2.2.2.2.2.2.2.2.1 hres_eq i j
        have hx_eq : normalRescaledMetric (g_aux ε) (fun y => (σ ε y)⁻¹) x = h_pb ε x :=
          hres_eq.self_of_nhds
        simp only [hric_c, ordinaryMetricInverse, hx_eq]
      rw [hTFS_congr] at h4
      have hσne : σ ε x ≠ 0 := hB.2.2.2.2.2.2.1
      calc normalTraceFreeHessianSchouten (g_aux ε) (σ ε) x a₁ b₁
          = σ ε x * ((σ ε x)⁻¹ * normalTraceFreeHessianSchouten (g_aux ε) (σ ε) x a₁ b₁) := by
            field_simp [hσne]
        _ = σ ε x * generationTraceFreeSchouten (h_pb ε) x a₁ b₁ := by rw [← h4]
    rw [fsc_jetTrunc_congr_germ N hrel]
    have hTFS_an : AnalyticAt ℂ (fun ε => generationTraceFreeSchouten (h_pb ε) x a₁ b₁) 0 := by
      unfold generationTraceFreeSchouten generationEinsteinTrace
      exact ((hric_an a₁ b₁).fun_sub
        (((Finset.analyticAt_fun_sum Finset.univ fun i _ =>
          Finset.analyticAt_fun_sum Finset.univ fun j _ =>
            (hinv_an i j).fun_mul (hric_an i j)).div_const).fun_mul (hpb_an a₁ b₁))).div_const
    rw [jetCalc.1.2.2.2.2.2.2.1 N (fsc_analyticAt_param_slice hxB0.1) hTFS_an, hTFS_pb, mul_zero]
  -- Step 7: Apply `T_5_4` clause (6) on `ball (0 : MPt) rSec` and identify `λ_σ(0) ≡ ε * Λ`
  obtain ⟨hParD, hLamConst, hRicPhys, hScaleCh⟩ :=
    hProp54.2.2.2.2.2 hrSec_pos g_aux σ
      (fun x hx a₁ b₁ => (hBoxAt 0 (Metric.mem_ball_self hrBox) x hx).2.2.2.2.2.1 a₁ b₁)
      (fun x hx => (hFlatAt x hx).2.2.2)
      hsym_gaux
      (fun x hx => (hBoxAt 0 (Metric.mem_ball_self hrBox) x hx).1)
      (fun x hx => (hBoxAt 0 (Metric.mem_ball_self hrBox) x hx).2.2.2.2.2.2.1)
      hTFHS
  have hLam0_eq : jetTrunc N (fun ε => normalProlongationLambda (g_aux ε) (σ ε) 0) =
      jetTrunc N (fun ε => ε * Λ) := by
    have h0mem : (0 : MPt) ∈ Metric.ball (0 : MPt) rSec := Metric.mem_ball_self hrSec_pos
    have hR0 := hRicPhys 0 h0mem (0, 0) (1, 1)
    have hres_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
        normalRescaledMetric (g_aux ε) (fun y => (σ ε y)⁻¹) =ᶠ[𝓝 (0 : MPt)] h_pb ε := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrBox] with ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : MPt) hrSec_pos] with y hy
      have hσy : σ ε y ≠ 0 := (hBoxAt ε hε y hy).2.2.2.2.2.2.1
      ext i j
      change (σ ε y)⁻¹ ^ 2 * (σ ε y ^ 2 * h_pb ε y i j) = h_pb ε y i j
      field_simp [hσy]
    have hL_eq : jetTrunc N (fun ε => generationRicci (normalRescaledMetric (g_aux ε) (fun y => (σ ε y)⁻¹)) 0 (0, 0) (1, 1)) =
        jetTrunc N (fun ε => generationRicci (h_pb ε) 0 (0, 0) (1, 1)) :=
      fsc_jetTrunc_congr_germ N (hres_ev.mono fun ε hε => jetCalc.2.2.2.2.2.2.2.2.2.1 hε (0, 0) (1, 1))
    have hR_eq : jetTrunc N (fun ε => normalProlongationLambda (g_aux ε) (σ ε) 0 *
        normalRescaledMetric (g_aux ε) (fun y => (σ ε y)⁻¹) 0 (0, 0) (1, 1)) =
        jetTrunc N (fun ε => normalProlongationLambda (g_aux ε) (σ ε) 0 * h_pb ε 0 (0, 0) (1, 1)) :=
      fsc_jetTrunc_congr_germ N (hres_ev.mono fun ε hε => by dsimp only; rw [hε.self_of_nhds])
    rw [hL_eq, hR_eq, hEinPb 0 h0mem (0, 0) (1, 1)] at hR0
    -- Analyticity of `λ_σ(0)` and `h_pb ε 0 (0, 0) (1, 1)` at `ε = 0`
    have hpb01_an : AnalyticAt ℂ (fun ε => h_pb ε 0 (0, 0) (1, 1)) 0 :=
      fsc_analyticAt_param_slice (hpb_an0 (0, 0) (1, 1))
    have hpb01_ne : h_pb 0 0 (0, 0) (1, 1) ≠ 0 := by
      rw [hpb00]; simp [FixedTangent.metric, FixedTangent.epsilonLower]
    have hlam_an : AnalyticAt ℂ (fun ε => normalProlongationLambda (g_aux ε) (σ ε) 0) 0 := by
      have h0B := hBoxAt 0 (Metric.mem_ball_self hrBox) 0 h0mem
      have hg_an := h0B.2.2.2.2.2.1
      have hg_det := h0B.2.2.2.2.2.2.2.2.1
      have hσ_an := h0B.1
      have hgrad_an : ∀ a₁ : Index, AnalyticAt ℂ (fun u : ℂ × MPt => normalGradient (g_aux u.1) (σ u.1) u.2 a₁) (0, 0) :=
        fun a₁ => by
          have hdef : ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
              normalGradient (g_aux u.1) (σ u.1) u.2 a₁ =
              ∑ j : Index, (g_aux u.1 u.2)⁻¹ a₁ j * coordinatePartial j (fun z : ℂ × MPt => σ z.1 z.2) u := by
            filter_upwards [hσ_an.eventually_analyticAt] with u hu
            unfold normalGradient Matrix.mulVec dotProduct
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            exact (ActualSpinTaylor.coordPartial_eq_fderiv (σ u.1) u.2
              (fsc_analyticAt_spatial_slice hu).differentiableAt j).symm
          exact (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
            (GenericAnalyticGeodesic.analyticAt_inverse_component g_aux hg_an hg_det a₁ j).fun_mul
              (analyticAt_coordinatePartial hσ_an j)).congr (hdef.mono fun _ h => h.symm)
      have hconn_an := GenericAnalyticGeodesic.analyticAt_connection_joint g_aux hg_an hg_det
      have hlap_an : AnalyticAt ℂ (fun u : ℂ × MPt => normalLaplacian (g_aux u.1) (σ u.1) u.2) (0, 0) := by
        have hdef : ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
            normalLaplacian (g_aux u.1) (σ u.1) u.2 =
            ∑ i : Index, (coordinatePartial i (fun z : ℂ × MPt => normalGradient (g_aux z.1) (σ z.1) z.2 i) u +
              ∑ a' : Index, ∑ b' : Index,
                connection (g_aux u.1) (ordinaryMetricInverse (g_aux u.1)) u.2 a' b' i *
                  (Pi.single i (1 : ℂ) : MPt) a' * normalGradient (g_aux u.1) (σ u.1) u.2 b') := by
          have hall_g : ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
              ∀ i, AnalyticAt ℂ (fun z : ℂ × MPt => normalGradient (g_aux z.1) (σ z.1) z.2 i) u :=
            Filter.eventually_all.mpr fun i => (hgrad_an i).eventually_analyticAt
          filter_upwards [hall_g] with u hu
          unfold normalLaplacian normalCovariantDerivative christoffelAction
          refine Finset.sum_congr rfl fun i _ => ?_
          change fderiv ℂ (normalGradient (g_aux u.1) (σ u.1)) u.2 (Pi.single i 1) i + _ = _
          congr 1
          have hgi : DifferentiableAt ℂ (normalGradient (g_aux u.1) (σ u.1)) u.2 :=
            (AnalyticAt.pi fun j => fsc_analyticAt_spatial_slice (hu j)).differentiableAt
          have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i).hasFDerivAt.comp
            u.2 hgi.hasFDerivAt
          have hf1 := congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single i 1)) hp.fderiv
          change fderiv ℂ (fun y => normalGradient (g_aux u.1) (σ u.1) y i) u.2 (Pi.single i 1) =
            fderiv ℂ (normalGradient (g_aux u.1) (σ u.1)) u.2 (Pi.single i 1) i at hf1
          rw [← hf1]
          exact (ActualSpinTaylor.coordPartial_eq_fderiv _ u.2
            (fsc_analyticAt_spatial_slice (hu i)).differentiableAt i).symm
        exact (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
          (analyticAt_coordinatePartial (hgrad_an i) i).fun_add
            (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
              Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
                ((hconn_an a' b' i).fun_mul analyticAt_const).fun_mul (hgrad_an b'))).congr
          (hdef.mono fun _ h => h.symm)
      have hsch_an : ∀ i j, AnalyticAt ℂ (fun u : ℂ × MPt => normalSchouten (g_aux u.1) u.2 i j) (0, 0) :=
        fun i j => by
          have hric_g := fsc_gfJointRicci g_aux (0, 0) hg_an hg_det
          have hsc : AnalyticAt ℂ (fun u : ℂ × MPt => ∑ a' : Index, ∑ b' : Index,
              (g_aux u.1 u.2)⁻¹ a' b' * generationRicci (g_aux u.1) u.2 a' b') (0, 0) :=
            Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
              Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
                (GenericAnalyticGeodesic.analyticAt_inverse_component g_aux hg_an hg_det a' b').fun_mul
                  (hric_g a' b')
          change AnalyticAt ℂ (fun u : ℂ × MPt =>
            (generationRicci (g_aux u.1) u.2 i j -
              (∑ a' : Index, ∑ b' : Index,
                (g_aux u.1 u.2)⁻¹ a' b' * generationRicci (g_aux u.1) u.2 a' b') / 6 *
              g_aux u.1 u.2 i j) / 2) (0, 0)
          exact ((hric_g i j).fun_sub ((hsc.div_const).fun_mul (hg_an i j))).div_const
      have hJ_an : AnalyticAt ℂ (fun u : ℂ × MPt => normalSchoutenTrace (g_aux u.1) u.2) (0, 0) := by
        unfold normalSchoutenTrace normalSchoutenSharp
        exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
          Finset.analyticAt_fun_sum Finset.univ fun k _ =>
            (GenericAnalyticGeodesic.analyticAt_inverse_component g_aux hg_an hg_det i k).fun_mul
              (hsch_an k i)
      have hrho_an : AnalyticAt ℂ (fun u : ℂ × MPt => normalProlongationRho (g_aux u.1) (σ u.1) u.2) (0, 0) := by
        unfold normalProlongationRho
        exact (hlap_an.fun_add (hJ_an.fun_mul hσ_an)).neg.div_const
      have hlam_joint : AnalyticAt ℂ (fun u : ℂ × MPt => normalProlongationLambda (g_aux u.1) (σ u.1) u.2) (0, 0) := by
        have hmp : AnalyticAt ℂ (fun u : ℂ × MPt =>
            metricPair (g_aux u.1 u.2) (normalGradient (g_aux u.1) (σ u.1) u.2)
              (normalGradient (g_aux u.1) (σ u.1) u.2)) (0, 0) := by
          unfold metricPair Matrix.mulVec dotProduct
          exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
            (hgrad_an i).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
              (hg_an i j).fun_mul (hgrad_an j))
        unfold normalProlongationLambda
        exact analyticAt_const.fun_mul (((analyticAt_const.fun_mul hσ_an).fun_mul hrho_an).fun_add hmp)
      exact fsc_analyticAt_param_slice hlam_joint
    have hεΛ_an : AnalyticAt ℂ (fun ε : ℂ => ε * Λ) 0 := analyticAt_id.fun_mul analyticAt_const
    rw [jetCalc.1.2.2.2.2.2.2.1 N hεΛ_an hpb01_an,
      jetCalc.1.2.2.2.2.2.2.1 N hlam_an hpb01_an] at hR0
    have hinv := (jetCalc.1.2.2.2.2.2.2.2.2.2.2.1 N hpb01_an hpb01_ne).2
    have hmul := congrArg (fun z => z * jetTrunc N (fun ε => (h_pb ε 0 (0, 0) (1, 1))⁻¹)) hR0
    simp only [mul_assoc, hinv, mul_one] at hmul
    exact hmul.symm
  -- Step 8: Assemble all clauses of `IsFiniteSixComponentProlongationWitness`
  refine ⟨hLraw, hPtLe, hDirLe, hTrans, hRehit', hCauchy', hCenter0', hAn, hEv', hMatTay, hFX,
    hIdem, hBundle, hBundleTrans, rSec, hrSec_pos, hrSec_pt, hσ0_ev, ?_, ?_, hRecL, ?_⟩
  · -- Per-point clauses on `Metric.ball (0 : MPt) rSec`
    intro x hx
    have hxB0 := hBoxAt 0 (Metric.mem_ball_self hrBox) x hx
    have hx_pt : x ∈ Metric.ball (0 : MPt) D.pointRadius := Metric.ball_subset_ball hrSec_pt hx
    have hFXx : F.X N p (.density false) x = jetTrunc N (fun ε => σ ε x) :=
      hFX (.density false) x ((hCorePt x hx_pt).2.1 false)
    have hLamX : jetTrunc N (fun ε => normalProlongationLambda (g_aux ε) (σ ε) x) =
        jetTrunc N (fun ε => ε * Λ) :=
      (hLamConst x hx).trans hLam0_eq
    refine ⟨hFXx, ?_, ?_, ?_, hLamX, hTFHS x hx, hParD x hx, ?_, ?_, ?_, ?_⟩
    · -- Six-component equality `selectedAuxiliaryTractor ≡ normalProlongationI`
      intro q
      by_cases hq5 : q = 5
      · subst hq5
        have hrel : (fun ε => selectedAuxiliaryTractor (χ ε) (L.metric ε) (σ ε) (ε * Λ) x 5 -
            normalProlongationI (g_aux ε) (σ ε) x 5) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => (normalProlongationLambda (g_aux ε) (σ ε) x - ε * Λ) * (6 * σ ε x)⁻¹ := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrBox] with ε hε
          have hB := hBoxAt ε hε x hx
          have h := (fsc_selected_vs_prolongation (χ ε) (L.metric ε) (σ ε) (ε * Λ) x
            hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1).2
          exact h.trans (div_eq_mul_inv _ _)
        -- Analyticity of both sides at `ε = 0`
        have hσx_an : AnalyticAt ℂ (fun ε => σ ε x) 0 := fsc_analyticAt_param_slice hxB0.1
        have h6σ_an : AnalyticAt ℂ (fun ε => (6 * σ ε x)⁻¹) 0 :=
          (analyticAt_const.fun_mul hσx_an).inv (mul_ne_zero (by norm_num) hxB0.2.2.2.2.2.2.1)
        have hsel_an : AnalyticAt ℂ (fun ε => selectedAuxiliaryTractor (χ ε) (L.metric ε) (σ ε) (ε * Λ) x 5) 0 := by
          have hgrad_h : ∀ i, AnalyticAt ℂ (fun ε => normalGradient (h_pb ε) (σ ε) x i) 0 := fun i => by
            have hdef : ∀ᶠ ε in 𝓝 (0 : ℂ), normalGradient (h_pb ε) (σ ε) x i =
                ∑ j : Index, (h_pb ε x)⁻¹ i j * coordinatePartial j (fun z : ℂ × MPt => σ z.1 z.2) (ε, x) := by
              filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrBox] with ε hε
              unfold normalGradient Matrix.mulVec dotProduct
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              exact (ActualSpinTaylor.coordPartial_eq_fderiv (σ ε) x
                (fsc_analyticAt_spatial_slice (hBoxAt ε hε x hx).1).differentiableAt j).symm
            exact (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
              (fsc_analyticAt_param_slice (GenericAnalyticGeodesic.analyticAt_inverse_component h_pb
                hxB0.2.2.2.2.1 hxB0.2.2.2.2.2.2.2.1 i j)).fun_mul
                (fsc_analyticAt_param_slice (analyticAt_coordinatePartial hxB0.1 j))).congr
              (hdef.mono fun _ h => h.symm)
          have hU_an : ∀ i, AnalyticAt ℂ (fun ε => normalScaleUpsilon (h_pb ε) (σ ε) x i) 0 :=
            fun i => (hσx_an.inv hxB0.2.2.2.2.2.2.1).fun_mul (hgrad_h i)
          have h5_eq : (fun ε => selectedAuxiliaryTractor (χ ε) (L.metric ε) (σ ε) (ε * Λ) x 5) =
              fun ε => (σ ε x)⁻¹ * (-(ε * Λ) / 6 - (1 / 2 : ℂ) *
                ∑ i : Index, normalScaleUpsilon (h_pb ε) (σ ε) x i *
                  ∑ j : Index, h_pb ε x i j * normalScaleUpsilon (h_pb ε) (σ ε) x j) := by
            funext ε
            unfold selectedAuxiliaryTractor normalTractorCoordinatePullback normalTractorScaleChange trI
            rw [fsc_trMu_trVec, Matrix.mulVec_zero, fsc_trMu_trVec]
            change (σ ε x)⁻¹ * (-(ε * Λ) / 6 - metricPair (h_pb ε x) _ 0 -
              (1 / 2) * metricPair (h_pb ε x) _ _) = _
            have hz : metricPair (h_pb ε x) (normalScaleUpsilon (h_pb ε) (σ ε) x) 0 = 0 := by
              simp [metricPair]
            rw [hz, sub_zero]
            rfl
          rw [h5_eq]
          exact (hσx_an.inv hxB0.2.2.2.2.2.2.1).fun_mul
            (((analyticAt_id.fun_mul analyticAt_const).neg.div_const).fun_sub
              (analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
                (hU_an i).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
                  (fsc_analyticAt_param_slice (hxB0.2.2.2.2.1 i j)).fun_mul (hU_an j)))))
        have hI5_an : AnalyticAt ℂ (fun ε => normalProlongationI (g_aux ε) (σ ε) x 5) 0 := by
          have hg_an := hxB0.2.2.2.2.2.1
          have hg_det := hxB0.2.2.2.2.2.2.2.2.1
          have hσ_an := hxB0.1
          have hgrad_an : ∀ a₁ : Index, AnalyticAt ℂ (fun u : ℂ × MPt => normalGradient (g_aux u.1) (σ u.1) u.2 a₁) (0, x) :=
            fun a₁ => by
              have hdef : ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), x),
                  normalGradient (g_aux u.1) (σ u.1) u.2 a₁ =
                  ∑ j : Index, (g_aux u.1 u.2)⁻¹ a₁ j * coordinatePartial j (fun z : ℂ × MPt => σ z.1 z.2) u := by
                filter_upwards [hσ_an.eventually_analyticAt] with u hu
                unfold normalGradient Matrix.mulVec dotProduct
                refine Finset.sum_congr rfl fun j _ => ?_
                congr 1
                exact (ActualSpinTaylor.coordPartial_eq_fderiv (σ u.1) u.2
                  (fsc_analyticAt_spatial_slice hu).differentiableAt j).symm
              exact (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
                (GenericAnalyticGeodesic.analyticAt_inverse_component g_aux hg_an hg_det a₁ j).fun_mul
                  (analyticAt_coordinatePartial hσ_an j)).congr (hdef.mono fun _ h => h.symm)
          have hconn_an := GenericAnalyticGeodesic.analyticAt_connection_joint g_aux hg_an hg_det
          have hlap_an : AnalyticAt ℂ (fun u : ℂ × MPt => normalLaplacian (g_aux u.1) (σ u.1) u.2) (0, x) := by
            have hdef : ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), x),
                normalLaplacian (g_aux u.1) (σ u.1) u.2 =
                ∑ i : Index, (coordinatePartial i (fun z : ℂ × MPt => normalGradient (g_aux z.1) (σ z.1) z.2 i) u +
                  ∑ a' : Index, ∑ b' : Index,
                    connection (g_aux u.1) (ordinaryMetricInverse (g_aux u.1)) u.2 a' b' i *
                      (Pi.single i (1 : ℂ) : MPt) a' * normalGradient (g_aux u.1) (σ u.1) u.2 b') := by
              have hall_g : ∀ᶠ u : ℂ × MPt in 𝓝 ((0 : ℂ), x),
                  ∀ i, AnalyticAt ℂ (fun z : ℂ × MPt => normalGradient (g_aux z.1) (σ z.1) z.2 i) u :=
                Filter.eventually_all.mpr fun i => (hgrad_an i).eventually_analyticAt
              filter_upwards [hall_g] with u hu
              unfold normalLaplacian normalCovariantDerivative christoffelAction
              refine Finset.sum_congr rfl fun i _ => ?_
              change fderiv ℂ (normalGradient (g_aux u.1) (σ u.1)) u.2 (Pi.single i 1) i + _ = _
              congr 1
              have hgi : DifferentiableAt ℂ (normalGradient (g_aux u.1) (σ u.1)) u.2 :=
                (AnalyticAt.pi fun j => fsc_analyticAt_spatial_slice (hu j)).differentiableAt
              have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i).hasFDerivAt.comp
                u.2 hgi.hasFDerivAt
              have hf1 := congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single i 1)) hp.fderiv
              change fderiv ℂ (fun y => normalGradient (g_aux u.1) (σ u.1) y i) u.2 (Pi.single i 1) =
                fderiv ℂ (normalGradient (g_aux u.1) (σ u.1)) u.2 (Pi.single i 1) i at hf1
              rw [← hf1]
              exact (ActualSpinTaylor.coordPartial_eq_fderiv _ u.2
                (fsc_analyticAt_spatial_slice (hu i)).differentiableAt i).symm
            exact (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
              (analyticAt_coordinatePartial (hgrad_an i) i).fun_add
                (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
                  Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
                    ((hconn_an a' b' i).fun_mul analyticAt_const).fun_mul (hgrad_an b'))).congr
              (hdef.mono fun _ h => h.symm)
          have hsch_an : ∀ i j, AnalyticAt ℂ (fun u : ℂ × MPt => normalSchouten (g_aux u.1) u.2 i j) (0, x) :=
            fun i j => by
              have hric_g := fsc_gfJointRicci g_aux (0, x) hg_an hg_det
              have hsc : AnalyticAt ℂ (fun u : ℂ × MPt => ∑ a' : Index, ∑ b' : Index,
                  (g_aux u.1 u.2)⁻¹ a' b' * generationRicci (g_aux u.1) u.2 a' b') (0, x) :=
                Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
                  Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
                    (GenericAnalyticGeodesic.analyticAt_inverse_component g_aux hg_an hg_det a' b').fun_mul
                      (hric_g a' b')
              change AnalyticAt ℂ (fun u : ℂ × MPt =>
                (generationRicci (g_aux u.1) u.2 i j -
                  (∑ a' : Index, ∑ b' : Index,
                    (g_aux u.1 u.2)⁻¹ a' b' * generationRicci (g_aux u.1) u.2 a' b') / 6 *
                  g_aux u.1 u.2 i j) / 2) (0, x)
              exact ((hric_g i j).fun_sub ((hsc.div_const).fun_mul (hg_an i j))).div_const
          have hJ_an : AnalyticAt ℂ (fun u : ℂ × MPt => normalSchoutenTrace (g_aux u.1) u.2) (0, x) := by
            unfold normalSchoutenTrace normalSchoutenSharp
            exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
              Finset.analyticAt_fun_sum Finset.univ fun k _ =>
                (GenericAnalyticGeodesic.analyticAt_inverse_component g_aux hg_an hg_det i k).fun_mul
                  (hsch_an k i)
          exact fsc_analyticAt_param_slice (hlap_an.fun_add (hJ_an.fun_mul hσ_an)).neg.div_const
        have hlamx_an : AnalyticAt ℂ (fun ε => normalProlongationLambda (g_aux ε) (σ ε) x) 0 := by
          have hg_an := hxB0.2.2.2.2.2.1
          have hg_det := hxB0.2.2.2.2.2.2.2.2.1
          have hgrad_an : ∀ a₁ : Index, AnalyticAt ℂ (fun ε => normalGradient (g_aux ε) (σ ε) x a₁) 0 :=
            fun a₁ => by
              have hdef : ∀ᶠ ε in 𝓝 (0 : ℂ), normalGradient (g_aux ε) (σ ε) x a₁ =
                  ∑ j : Index, (g_aux ε x)⁻¹ a₁ j * coordinatePartial j (fun z : ℂ × MPt => σ z.1 z.2) (ε, x) := by
                filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrBox] with ε hε
                unfold normalGradient Matrix.mulVec dotProduct
                refine Finset.sum_congr rfl fun j _ => ?_
                congr 1
                exact (ActualSpinTaylor.coordPartial_eq_fderiv (σ ε) x
                  (fsc_analyticAt_spatial_slice (hBoxAt ε hε x hx).1).differentiableAt j).symm
              exact (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
                (fsc_analyticAt_param_slice (GenericAnalyticGeodesic.analyticAt_inverse_component g_aux hg_an hg_det a₁ j)).fun_mul
                  (fsc_analyticAt_param_slice (analyticAt_coordinatePartial hxB0.1 j))).congr
                (hdef.mono fun _ h => h.symm)
          unfold normalProlongationLambda
          refine analyticAt_const.fun_mul (((analyticAt_const.fun_mul hσx_an).fun_mul hI5_an).fun_add ?_)
          unfold metricPair Matrix.mulVec dotProduct
          exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
            (hgrad_an i).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
              (fsc_analyticAt_param_slice (hg_an i j)).fun_mul (hgrad_an j))
        have hεΛ_an : AnalyticAt ℂ (fun ε : ℂ => ε * Λ) 0 := analyticAt_id.fun_mul analyticAt_const
        have hzero : jetTrunc N (fun ε => selectedAuxiliaryTractor (χ ε) (L.metric ε) (σ ε) (ε * Λ) x 5 -
            normalProlongationI (g_aux ε) (σ ε) x 5) = 0 := by
          rw [fsc_jetTrunc_congr_germ N hrel,
            jetCalc.1.2.2.2.2.2.2.1 N (hlamx_an.fun_sub hεΛ_an) h6σ_an,
            jetCalc.1.2.2.2.2.2.2.2.2.1 N hlamx_an hεΛ_an,
            hLamX, sub_self, zero_mul]
        rw [jetCalc.1.2.2.2.2.2.2.2.2.1 N hsel_an hI5_an] at hzero
        exact sub_eq_zero.mp hzero
      · apply fsc_jetTrunc_congr_germ N
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrBox] with ε hε
        have hB := hBoxAt ε hε x hx
        exact (fsc_selected_vs_prolongation (χ ε) (L.metric ε) (σ ε) (ε * Λ) x
          hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1).1 q hq5
    · -- Middle 4-component gradient
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrBox] with ε hε
      have hB := hBoxAt ε hε x hx
      refine ⟨fsc_trMu_trVec _ _ _, fun v => ?_⟩
      unfold normalProlongationI
      rw [fsc_trMu_trVec]
      exact fsc_metricPair_gradient (g_aux ε) (σ ε) x hB.2.2.2.2.2.2.2.2.1 v
    · -- Tractor norm = `-εΛ/3`
      have hnorm_eq : (fun ε => trFormAt (g_aux ε x)
          (normalProlongationI (g_aux ε) (σ ε) x) (normalProlongationI (g_aux ε) (σ ε) x)) =
          fun ε => -(normalProlongationLambda (g_aux ε) (σ ε) x) / 3 :=
        funext fun ε => hProp54.2.1 (g_aux ε) (σ ε) x
      rw [hnorm_eq]
      have hdiv : ∀ f : ℂ → ℂ, (fun ε => -f ε / (3 : ℂ)) = fun ε => (-1 / 3 : ℂ) * f ε :=
        fun _ => funext fun _ => by ring
      rw [hdiv, hdiv]
      -- Use linear coefficient scaling via `ampTaylorCoeff`
      rw [jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N]
      intro k hk
      have hc : ∀ f : ℂ → ℂ, ampTaylorCoeff (fun ε => (-1 / 3 : ℂ) * f ε) k = (-1 / 3 : ℂ) * ampTaylorCoeff f k := by
        intro f; unfold ampTaylorCoeff
        rw [iteratedDeriv_const_mul_field]; ring
      rw [hc, hc, (jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N _ _).mp hLamX k hk]
    · -- Inverse scale change `≡ trI(εΛ)`
      intro q
      rw [hScaleCh x hx q]
      fin_cases q
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · change jetTrunc N (fun ε => -(normalProlongationLambda (g_aux ε) (σ ε) 0) / 6) =
          jetTrunc N (fun ε => -(ε * Λ) / 6)
        rw [jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N]
        intro k hk
        have hc : ∀ f : ℂ → ℂ, ampTaylorCoeff (fun ε => -f ε / (6 : ℂ)) k = (-1 / 6 : ℂ) * ampTaylorCoeff f k := by
          intro f; unfold ampTaylorCoeff
          have hfun : (fun ε => -f ε / (6 : ℂ)) = fun ε => (-1 / 6 : ℂ) * f ε := funext fun _ => by ring
          rw [hfun, iteratedDeriv_const_mul_field]; ring
        rw [hc, hc, (jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N _ _).mp hLam0_eq k hk]
    · -- Position pairing = `F.X N p (.density false) x`
      have hpair : (fun ε => trFormAt (g_aux ε x) (normalProlongationI (g_aux ε) (σ ε) x) trX) =
          fun ε => σ ε x := funext fun ε => fsc_trFormAt_trX (g_aux ε x) _ _ _
      rw [hpair, hFXx]
    · -- Finite-order Einstein equation on `L.metric`
      exact fun a₁ b₁ => hEinBall (y := x)
        (by simpa [dist_zero_right] using (mem_ball_zero_iff.mp hx).trans hrSec_ein) a₁ b₁
    · -- Spatial 2-jets of `F.X (.density false)` match `ampTaylorCoeff (σ)`
      intro l hl m _
      have hev_y : (fun y : MPt => jetCoeff N (F.X N p (.density false) y) l) =ᶠ[𝓝 x]
          fun y : MPt => ampTaylorCoeff (fun ε => σ ε y) l := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        rw [hFX (.density false) y ((hCorePt y (Metric.ball_subset_ball hrSec_pt hy)).2.1 false),
          hCoeffTrunc N (fun ε => σ ε y) l, ite_eq_left hl]
      exact (hev_y.iteratedFDeriv ℂ m).eq_of_nhds
  · -- Connection of 4-component gradient `trMu I_σ` to 1-component ray Cauchy slope `Y(.cauchy i 1)`
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrBox] with ε hε i z x_ray hx0 hxd hjet
    have hB := hBoxAt ε hε (x_ray 0) hx0
    have hq0 := congrFun hjet 0
    have hq1 := congrFun hjet 1
    simp only [opticalCauchyJet, Matrix.cons_val_zero, Matrix.cons_val_one] at hq0 hq1
    refine ⟨hq0, ?_⟩
    rw [hq1]
    unfold normalProlongationI
    rw [fsc_trMu_trVec]
    have hσs : DifferentiableAt ℂ (σ ε) (x_ray 0) := (fsc_analyticAt_spatial_slice hB.1).differentiableAt
    have hcomp := hσs.hasFDerivAt.comp_hasDerivAt 0 hxd.hasDerivAt
    change deriv (σ ε ∘ x_ray) 0 = _
    rw [hcomp.deriv]
    exact (fsc_metricPair_gradient (g_aux ε) (σ ε) (x_ray 0) hB.2.2.2.2.2.2.2.2.1
      (deriv x_ray 0)).symm
  · -- Metric spatial Taylor jets match `F.formalMetric N p`
    intro i j d
    rw [hFM_eq]
    rfl

/-! ### Part 4: Flat `ε = 0` Evaluation Identity (`fsc_flat_eval_id`) -/

private theorem fsc_p1Normal_norm_le (c : Bool) (ζ : ℂ) : ‖(p1Normal c ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge h)

private theorem fsc_nullDir_skyMult (a b : Bool) (z : ℂ × ℂ) :
    nullDir (a, b) z = skyMult z • nullDir (skyChart a b z) (skyCoord a b z) := by
  have hsp : ∀ (c : Bool) (ζ : ℂ) (s : SpinIndex),
      p1Spinor c ζ s = (if ‖ζ‖ ≤ 1 then (1 : ℂ) else ζ) *
        p1Spinor (p1Normal c ζ).1 (p1Normal c ζ).2 s := by
    intro c ζ s
    by_cases h : ‖ζ‖ ≤ 1
    · simp [p1Normal, h]
    · have hne : ζ ≠ 0 := by
        intro hz; subst hz; simp at h
      simp only [p1Normal, ite_eq_right h]
      cases c <;> fin_cases s <;> simp [p1Spinor, p1Hat, mul_inv_cancel₀ hne]
  funext ⟨s₁, s₂⟩
  simp only [nullDir, skyMult, skyChart, skyCoord, Pi.smul_apply, smul_eq_mul]
  rw [hsp a z.1 s₁, hsp b z.2 s₂]
  ring

private theorem fsc_nullDir_norm_le (c : Bool × Bool) {z : ℂ × ℂ}
    (h1 : ‖z.1‖ ≤ 1) (h2 : ‖z.2‖ ≤ 1) : ‖nullDir c z‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ⟨s₁, s₂⟩ => ?_
  change ‖p1Spinor c.1 z.1 s₁ * p1Spinor c.2 z.2 s₂‖ ≤ 1
  rw [norm_mul]
  have hs1 : ‖p1Spinor c.1 z.1 s₁‖ ≤ 1 := by
    unfold p1Spinor; split_ifs <;> [simp; exact h1]
  have hs2 : ‖p1Spinor c.2 z.2 s₂‖ ≤ 1 := by
    unfold p1Spinor; split_ifs <;> [simp; exact h2]
  calc ‖p1Spinor c.1 z.1 s₁‖ * ‖p1Spinor c.2 z.2 s₂‖
      ≤ 1 * 1 := mul_le_mul hs1 hs2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem fsc_hitBase_mk (c : Bool × Bool) {y' : Point}
    (hy0 : y' (p1Hat c.1, p1Hat c.2) = 0) (z₁ z₂ : ℂ) :
    hitBase c ![y' (p1Other c.1, p1Hat c.2), y' (p1Hat c.1, p1Other c.2),
      y' (p1Other c.1, p1Other c.2), z₁, z₂] = y' := by
  rcases c with ⟨c₁, c₂⟩
  funext ⟨p₁, p₂⟩
  dsimp only at hy0
  cases c₁ <;> cases c₂ <;> simp only [p1Hat] at hy0 <;>
    fin_cases p₁ <;> fin_cases p₂ <;>
    simp [hitBase, p1Hat, p1Other] <;>
    exact hy0.symm

private theorem fsc_flat_sky_coords {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {R_hit T_hit : ℝ} (hR : 0 < R_hit) (h3RT : 3 * R_hit ≤ T_hit)
    {F₀ : Point → Matrix Index Index ℂ} {γ₀ : Point → Point → ℂ → Point}
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F₀ x = 1)
    (hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit,
      γ₀ x v t = x + t • v)
    (hHitTr : IsHitTransition F₀ γ₀ T_hit R_hit P.physicalChart
      (hitTransition F₀ γ₀ T_hit R_hit P.physicalChart))
    {y : MPt} (hy : ‖y‖ < R_hit / 5) (a₀ b₀ : ℂ) :
    let i₀ : K5Chart := (false, false)
    let O₀ := fun i j => hitOverlap F₀ γ₀ T_hit R_hit (P.physicalChart i) (P.physicalChart j)
    let φ₀ := hitTransition F₀ γ₀ T_hit R_hit P.physicalChart
    let old := skyFamily F₀ γ₀ T_hit R_hit P.physicalChart y true true (a₀, b₀)
    let u₀ := atlasCoord φ₀ old i₀
    AtlasInChart O₀ old i₀ → u₀ ∈ canonChart R_hit (true, true) →
    u₀ 3 = a₀ ∧ u₀ 4 = b₀ ∧
    u₀ 0 = y (0, 1) - y (1, 1) * a₀ ∧
    u₀ 1 = y (1, 0) - y (1, 1) * b₀ ∧
    u₀ 2 = y (0, 0) - y (1, 1) * a₀ * b₀ := by
  intro i₀ O₀ φ₀ old u₀ hIn hu₀
  have hi₀_chart : P.physicalChart i₀ = (true, true) := by
    have h := hP.2.2.2.1 i₀
    simpa [i₀] using h
  let c_sky : Bool × Bool := skyChart true true (a₀, b₀)
  let z_sky : ℂ × ℂ := skyCoord true true (a₀, b₀)
  let v_sky : Point := nullDir c_sky z_sky
  have hz1 : ‖z_sky.1‖ ≤ 1 := fsc_p1Normal_norm_le true a₀
  have hz2 : ‖z_sky.2‖ ≤ 1 := fsc_p1Normal_norm_le true b₀
  have hv_norm : ‖v_sky‖ ≤ 1 := fsc_nullDir_norm_le c_sky hz1 hz2
  have hv_5 : ‖v_sky‖ < 5 := by linarith
  have hyR : ‖y‖ < R_hit := by linarith
  have hFy : F₀ y = 1 := hF0 y (mem_ball_zero_iff.mpr hyR)
  have hFvy : (F₀ y).mulVec v_sky = v_sky := by rw [hFy, Matrix.one_mulVec]
  have hlin_deriv : ∀ (a k : Point) (τ : ℂ), ‖a‖ < R_hit → ‖k‖ < 5 → ‖τ‖ < T_hit →
      γ₀ a k τ = a + τ • k ∧ deriv (γ₀ a k) τ = k := by
    intro a k τ ha hk hτ
    have hγ_ev : γ₀ a k =ᶠ[𝓝 τ] fun t => a + t • k :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hτ)) fun t ht =>
        hγ0 a (mem_ball_zero_iff.mpr ha) k (mem_ball_zero_iff.mpr hk) t ht
    refine ⟨hγ0 a (mem_ball_zero_iff.mpr ha) k (mem_ball_zero_iff.mpr hk) τ
      (mem_ball_zero_iff.mpr hτ), ?_⟩
    rw [hγ_ev.deriv_eq]
    have hd : HasDerivAt (fun t : ℂ => a + t • k) k τ := by
      simpa only [zero_add, one_smul] using
        (hasDerivAt_const τ a).fun_add ((hasDerivAt_id' τ).smul_const k)
    exact hd.deriv
  -- Existence witness for `skyHits`, giving `Classical.epsilon_spec` for `skyBranch`
  have hEx : ∃ p : P9Pt × ℂ × ℂ, skyHits F₀ γ₀ T_hit R_hit y c_sky z_sky p.1 p.2.1 p.2.2 := by
    let τw : ℂ := -y (p1Hat c_sky.1, p1Hat c_sky.2)
    have hτw_le : ‖τw‖ ≤ ‖y‖ := by
      dsimp only [τw]; rw [norm_neg]; exact norm_le_pi_norm y _
    have hτw_T : ‖τw‖ < T_hit := by linarith
    let y' : Point := y + τw • v_sky
    have hy'0 : y' (p1Hat c_sky.1, p1Hat c_sky.2) = 0 := by
      change y (p1Hat c_sky.1, p1Hat c_sky.2) +
        (-y (p1Hat c_sky.1, p1Hat c_sky.2)) * (p1Spinor c_sky.1 z_sky.1 (p1Hat c_sky.1) *
          p1Spinor c_sky.2 z_sky.2 (p1Hat c_sky.2)) = 0
      simp [p1Spinor]
    let w_wit : P9Pt := ![y' (p1Other c_sky.1, p1Hat c_sky.2),
      y' (p1Hat c_sky.1, p1Other c_sky.2), y' (p1Other c_sky.1, p1Other c_sky.2),
      z_sky.1, z_sky.2]
    have hhb : hitBase c_sky w_wit = y' := fsc_hitBase_mk c_sky hy'0 z_sky.1 z_sky.2
    have hy'_norm : ‖y'‖ < R_hit := by
      calc ‖y'‖ = ‖y + τw • v_sky‖ := rfl
        _ ≤ ‖y‖ + ‖τw‖ * ‖v_sky‖ := by rw [← norm_smul]; exact norm_add_le _ _
        _ ≤ ‖y‖ + ‖y‖ * 1 := by
            gcongr
        _ < R_hit := by linarith
    have hw_chart : w_wit ∈ canonChart R_hit c_sky := by
      refine ⟨by rw [hhb]; exact hy'_norm, ?_, ?_⟩
      · change ‖z_sky.1‖ < 2; linarith
      · change ‖z_sky.2‖ < 2; linarith
    have hld := hlin_deriv y v_sky τw hyR hv_5 hτw_T
    refine ⟨(w_wit, 1, τw), hw_chart, one_ne_zero, hτw_T, ?_, ?_⟩
    · rw [hFvy, hld.1, hhb]
    · rw [hFvy, hld.2, one_smul]
      unfold canonDir hitDir
      rw [hhb, hF0 y' (mem_ball_zero_iff.mpr hy'_norm), Matrix.one_mulVec]
      rfl
  have hSpec := Classical.epsilon_spec hEx
  set sb := skyBranch F₀ γ₀ T_hit R_hit y c_sky z_sky
  have hSky : skyHits F₀ γ₀ T_hit R_hit y c_sky z_sky sb.1 sb.2.1 sb.2.2 := hSpec
  obtain ⟨hw_sky, _hs_ne, hτ_sky_T, hγ_sky, hd_sky⟩ := hSky
  have hld_sky := hlin_deriv y v_sky sb.2.2 hyR hv_5 hτ_sky_T
  rw [hFvy, hld_sky.1] at hγ_sky
  rw [hFvy, hld_sky.2] at hd_sky
  have hF_wsky : F₀ (hitBase c_sky sb.1) = 1 := hF0 _ (mem_ball_zero_iff.mpr hw_sky.1)
  have hcd_wsky : canonDir F₀ c_sky sb.1 = nullDir c_sky (sb.1 3, sb.1 4) := by
    unfold canonDir hitDir; rw [hF_wsky, Matrix.one_mulVec]
  rw [hcd_wsky] at hd_sky
  -- Apply `IsHitTransition` from `old.1` to `i₀`
  have hj_chart : P.physicalChart old.1 = c_sky := P.physicalChart.apply_symm_apply c_sky
  have hIn' : sb.1 ∈ hitOverlap F₀ γ₀ T_hit R_hit (P.physicalChart old.1) (P.physicalChart i₀) := hIn
  obtain ⟨_hu₀_ch, s₁, τ₁, ⟨hτ₁_T, hγ₁, hd₁⟩, _⟩ := hHitTr old.1 i₀ sb.1 hIn'
  change γ₀ (hitBase (P.physicalChart old.1) sb.1) (canonDir F₀ (P.physicalChart old.1) sb.1) τ₁ =
    hitBase (P.physicalChart i₀) u₀ at hγ₁
  change deriv (γ₀ (hitBase (P.physicalChart old.1) sb.1) (canonDir F₀ (P.physicalChart old.1) sb.1)) τ₁ =
    s₁ • canonDir F₀ (P.physicalChart i₀) u₀ at hd₁
  rw [hj_chart, hi₀_chart, hcd_wsky] at hγ₁ hd₁
  have hF_u₀ : F₀ (hitBase (true, true) u₀) = 1 := hF0 _ (mem_ball_zero_iff.mpr hu₀.1)
  have hcd_u₀ : canonDir F₀ (true, true) u₀ = nullDir (true, true) (u₀ 3, u₀ 4) := by
    unfold canonDir hitDir; rw [hF_u₀, Matrix.one_mulVec]
  rw [hcd_u₀] at hd₁
  have hk_wsky_5 : ‖nullDir c_sky (sb.1 3, sb.1 4)‖ < 5 := by
    refine (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 5)).mpr fun ⟨s₁', s₂'⟩ => ?_
    change ‖p1Spinor c_sky.1 (sb.1 3) s₁' * p1Spinor c_sky.2 (sb.1 4) s₂'‖ < 5
    rw [norm_mul]
    have h1 : ‖p1Spinor c_sky.1 (sb.1 3) s₁'‖ ≤ 2 := by
      unfold p1Spinor; split_ifs <;> [norm_num; exact hw_sky.2.1.le]
    have h2 : ‖p1Spinor c_sky.2 (sb.1 4) s₂'‖ ≤ 2 := by
      unfold p1Spinor; split_ifs <;> [norm_num; exact hw_sky.2.2.le]
    have hp : ‖p1Spinor c_sky.1 (sb.1 3) s₁'‖ * ‖p1Spinor c_sky.2 (sb.1 4) s₂'‖ ≤ 4 := by
      calc _ ≤ 2 * 2 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    linarith
  have hld₁ := hlin_deriv (hitBase c_sky sb.1) (nullDir c_sky (sb.1 3, sb.1 4)) τ₁
    hw_sky.1 hk_wsky_5 hτ₁_T
  rw [hld₁.1] at hγ₁
  rw [hld₁.2] at hd₁
  -- Velocity identity: `u₀ 3 = a₀` and `u₀ 4 = b₀`
  have hdir_eq : nullDir (true, true) (a₀, b₀) =
      (skyMult (a₀, b₀) * (sb.2.1 * s₁)) • nullDir (true, true) (u₀ 3, u₀ 4) := by
    calc nullDir (true, true) (a₀, b₀)
        = skyMult (a₀, b₀) • v_sky := fsc_nullDir_skyMult true true (a₀, b₀)
      _ = skyMult (a₀, b₀) • (sb.2.1 • nullDir c_sky (sb.1 3, sb.1 4)) := by rw [hd_sky]
      _ = skyMult (a₀, b₀) • (sb.2.1 • (s₁ • nullDir (true, true) (u₀ 3, u₀ 4))) := by rw [hd₁]
      _ = (skyMult (a₀, b₀) * (sb.2.1 * s₁)) • nullDir (true, true) (u₀ 3, u₀ 4) := by
          simp only [smul_smul]
  have hsc1 : skyMult (a₀, b₀) * (sb.2.1 * s₁) = 1 := by
    have h11 := congrFun hdir_eq (1, 1)
    simp only [nullDir, p1Spinor, p1Hat, Pi.smul_apply, smul_eq_mul, ↓reduceIte, mul_one] at h11
    exact h11.symm
  rw [hsc1, one_smul] at hdir_eq
  have hu3 : u₀ 3 = a₀ := by
    have h01 := congrFun hdir_eq (0, 1)
    simp only [nullDir, p1Spinor, p1Hat, ↓reduceIte, mul_one] at h01
    simpa using h01.symm
  have hu4 : u₀ 4 = b₀ := by
    have h10 := congrFun hdir_eq (1, 0)
    simp only [nullDir, p1Spinor, p1Hat, ↓reduceIte, one_mul] at h10
    simpa using h10.symm
  -- Position identity: `hitBase (true, true) u₀ = y + (-y (1, 1)) • nullDir (true, true) (a₀, b₀)`
  let τ_tot : ℂ := sb.2.2 * (sb.2.1 * s₁) + τ₁ * s₁
  have hpos : hitBase (true, true) u₀ = y + τ_tot • nullDir (true, true) (a₀, b₀) := by
    rw [← hγ₁, ← hγ_sky, hd_sky, hd₁, hu3, hu4]
    funext p
    simp only [τ_tot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hτ_val : τ_tot = -y (1, 1) := by
    have h11 := congrFun hpos (1, 1)
    simp only [hitBase, nullDir, p1Spinor, p1Hat, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ↓reduceIte, mul_one] at h11
    linear_combination -h11
  rw [hτ_val] at hpos
  refine ⟨hu3, hu4, ?_, ?_, ?_⟩
  · have h01 := congrFun hpos (0, 1)
    simp only [hitBase, nullDir, p1Spinor, p1Hat, p1Other, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h01
    simpa [sub_eq_add_neg] using h01
  · have h10 := congrFun hpos (1, 0)
    simp only [hitBase, nullDir, p1Spinor, p1Hat, p1Other, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h10
    simpa [sub_eq_add_neg] using h10
  · have h00 := congrFun hpos (0, 0)
    simp [hitBase, nullDir, p1Spinor, p1Hat, p1Other] at h00
    linear_combination h00

private theorem fsc_flat_eval_id {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {δ Rd r rg aff δ₁ R₁ η_ov m R_hit T_hit ρE : ℝ}
    (hδ : 0 < δ) (hRd : 1 < Rd) (hr : 0 < r) (hrE : r ≤ ρE / 100)
    (hR : 0 < R_hit) (h3RT : 3 * R_hit ≤ T_hit) (hρE : 0 < ρE)
    {F₀ : Point → Matrix Index Index ℂ} {γ₀ : Point → Point → ℂ → Point}
    {I₀ E4₀ : MPt → MPt} {Y₀ : StoredRayTuple ℂ} {physical₀ normalized₀ : RayTuple K5Chart}
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F₀ x = 1)
    (hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit,
      γ₀ x v t = x + t • v)
    (hHitTr : IsHitTransition F₀ γ₀ T_hit R_hit P.physicalChart
      (hitTransition F₀ γ₀ T_hit R_hit P.physicalChart))
    (hPhysEq : physical₀.2.1 = (fun i j => hitOverlap F₀ γ₀ T_hit R_hit (P.physicalChart i) (P.physicalChart j)) ∧
      physical₀.2.2.1 = hitTransition F₀ γ₀ T_hit R_hit P.physicalChart ∧
      physical₀.2.2.2.2.2.1 = skyFamily F₀ γ₀ T_hit R_hit P.physicalChart ∧
      physical₀.1 = fun i => canonChart R_hit (P.physicalChart i))
    (hMoser0 : ∀ z ∈ k5Tube δ Rd, storedMoser Y₀ (false, false) true (generationFlatToPhysical z) = z)
    (hLCN : IsLaunchChartNormalization P (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m) Y₀ physical₀ normalized₀)
    (hCDS : CentralDirectionStorage Y₀)
    (hEv0 : ∀ x, storedEval Y₀ true x = I₀ x ∧ storedEval Y₀ false x = E4₀ x)
    (hE4inv : ∀ y ∈ ball (0 : MPt) ρE, I₀ (E4₀ y) = y ∧ E4₀ (I₀ y) = y ∧ ‖E4₀ y‖ ≤ 2 * ‖y‖)
    (hE4_cont : ContinuousAt E4₀ 0)
    (hAn_w : ∀ s : Fin 2, AnalyticOnNhd ℂ (fun v : MPt × K5Dir => Y₀ (.graphDirectionInverse (false, false) s) v)
      (ball (0 : MPt) r ×ˢ ball (0 : K5Dir) Rd)) :
    ∀ᶠ x in 𝓝 (0 : MPt), storedEval Y₀ true x = x := by
  let i₀ : K5Chart := (false, false)
  let O₀ := fun i j => hitOverlap F₀ γ₀ T_hit R_hit (P.physicalChart i) (P.physicalChart j)
  let φ₀ := hitTransition F₀ γ₀ T_hit R_hit P.physicalChart
  let Q₀ := skyFamily F₀ γ₀ T_hit R_hit P.physicalChart
  have hi₀_chart : P.physicalChart i₀ = (true, true) := by
    have h := hP.2.2.2.1 i₀
    simpa [i₀] using h
  -- Unpack `hLCN` at points `x ∈ ball 0 r`
  have hLCN_pt : ∀ x ∈ ball (0 : MPt) r,
      storedEval Y₀ false x = generationEvaluation (fun q => Y₀ (.graphBeforeEvaluation i₀) (x, q)) ∧
      ∀ q : K5Dir, ‖q‖ < Rd →
        let w := fun s => Y₀ (.graphDirectionInverse i₀ s) (x, q)
        let old := Q₀ (storedEval Y₀ true x) true true (w 0, w 1)
        let u₀ := atlasCoord φ₀ old i₀
        AtlasInChart O₀ old i₀ ∧ u₀ ∈ canonChart R_hit (true, true) ∧
        Y₀ (.graph i₀) (x, q) = Y₀ (.graphBeforeEvaluation i₀) (storedEval Y₀ true x, q) ∧
        storedMoser Y₀ i₀ true u₀ = k5Jet1 (fun q' => Y₀ (.graph i₀) (x, q')) q := by
    rcases hp0 : physical₀ with ⟨U₀', O₀', φ₀', α₀', c₀', Q₀', G₀', H₀', I₀', Y₀', T₀'⟩
    rcases hn0 : normalized₀ with ⟨U', O', φ', α', c', Q', G', H', I', Y', T'⟩
    rw [hp0, hn0] at hLCN
    simp only [hp0] at hPhysEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hPhysEq
    intro x hx
    have hx' := hLCN.2.2 x hx
    refine ⟨hx'.2.1, fun q hq => ?_⟩
    have hq' := hx'.2.2.2.2 i₀ q hq
    simp only [hi₀_chart] at hq'
    exact ⟨hq'.1, hq'.2.2.1, hq'.2.2.2.2.2.1, hq'.2.2.2.2.2.2⟩
  -- Key step: whenever `‖w 0‖ < Rd`, `‖w 1‖ < Rd`, and `(1 + Rd) * ‖y‖ < δ`,
  -- `w = -q` and `graphBeforeEvaluation (y, q) = y(0,0) + q 0 * y(1,0) + q 1 * y(0,1) + q 0 * q 1 * y(1,1)`
  have hKey : ∀ y : MPt, ‖y‖ < r / 3 → ‖y‖ < R_hit / 5 → (1 + Rd) * ‖y‖ < δ →
      ∀ q : K5Dir, ‖q‖ < Rd →
        let x := E4₀ y
        let w := fun s => Y₀ (.graphDirectionInverse i₀ s) (x, q)
        ‖w 0‖ < Rd → ‖w 1‖ < Rd →
        w 0 = -q 0 ∧ w 1 = -q 1 ∧
        Y₀ (.graphBeforeEvaluation i₀) (y, q) =
          y (0, 0) + q 0 * y (1, 0) + q 1 * y (0, 1) + q 0 * q 1 * y (1, 1) := by
    intro y hy_r hy_R hy_δ q hq x w hw0 hw1
    have hy_E : y ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr (by linarith)
    have hE4y := hE4inv y hy_E
    have hx_r : x ∈ ball (0 : MPt) r := mem_ball_zero_iff.mpr (by linarith [hE4y.2.2])
    have hIx : storedEval Y₀ true x = y := by rw [(hEv0 x).1]; exact hE4y.1
    obtain ⟨hIn, hu₀_ch, hgr_eq, hmod_eq⟩ := (hLCN_pt x hx_r).2 q hq
    rw [hIx] at hIn hu₀_ch hgr_eq hmod_eq
    set u₀ := atlasCoord φ₀ (Q₀ y true true (w 0, w 1)) i₀
    obtain ⟨hu3, hu4, hu0, hu1, hu2⟩ := fsc_flat_sky_coords hP hR h3RT hF0 hγ0 hHitTr hy_R (w 0) (w 1) hIn hu₀_ch
    change u₀ 3 = w 0 at hu3
    change u₀ 4 = w 1 at hu4
    change u₀ 0 = y (0, 1) - y (1, 1) * w 0 at hu0
    change u₀ 1 = y (1, 0) - y (1, 1) * w 1 at hu1
    change u₀ 2 = y (0, 0) - y (1, 1) * w 0 * w 1 at hu2
    let z : P9Pt := generationFlatFromPhysical u₀
    have hz0 : z 0 = y (0, 0) - w 1 * y (0, 1) := by
      change u₀ 2 - u₀ 4 * u₀ 0 = _
      rw [hu2, hu4, hu0]; ring
    have hz1 : z 1 = y (1, 0) - w 1 * y (1, 1) := by
      change u₀ 1 = _; rw [hu1]; ring
    have hz2 : z 2 = -w 0 := by change -u₀ 3 = _; rw [hu3]
    have hz3 : z 3 = -(y (0, 1) - y (1, 1) * w 0) := by change -u₀ 0 = _; rw [hu0]
    have hz4 : z 4 = -w 1 := by change -u₀ 4 = _; rw [hu4]
    have hbound : ∀ (c₁ c₂ v : ℂ), ‖c₁‖ ≤ ‖y‖ → ‖c₂‖ ≤ ‖y‖ → ‖v‖ < Rd → ‖c₁ - v * c₂‖ < δ := by
      intro c₁ c₂ v hc1 hc2 hv
      calc ‖c₁ - v * c₂‖ ≤ ‖c₁‖ + ‖v‖ * ‖c₂‖ := by rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ ‖y‖ + Rd * ‖y‖ := by
            have h1 : ‖v‖ * ‖c₂‖ ≤ Rd * ‖y‖ :=
              mul_le_mul hv.le hc2 (norm_nonneg _) (by linarith)
            linarith
        _ = (1 + Rd) * ‖y‖ := by ring
        _ < δ := hy_δ
    have hz_tube : z ∈ k5Tube δ Rd := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hz0]; exact hbound _ _ _ (norm_le_pi_norm y _) (norm_le_pi_norm y _) hw1
      · rw [hz1]; exact hbound _ _ _ (norm_le_pi_norm y _) (norm_le_pi_norm y _) hw1
      · rw [hz3, norm_neg]
        have h' : y (0, 1) - y (1, 1) * w 0 = y (0, 1) - w 0 * y (1, 1) := by ring
        rw [h']; exact hbound _ _ _ (norm_le_pi_norm y _) (norm_le_pi_norm y _) hw0
      · rw [hz2, norm_neg]; exact hw0
      · rw [hz4, norm_neg]; exact hw1
    have hftp : generationFlatToPhysical z = u₀ := by
      funext k; fin_cases k <;> simp [z, generationFlatToPhysical, generationFlatFromPhysical]
    have hmod_z : storedMoser Y₀ i₀ true u₀ = z := by
      rw [← hftp]; exact hMoser0 z hz_tube
    rw [hmod_z] at hmod_eq
    have hw0_eq : w 0 = -q 0 := by
      have h2 := congrFun hmod_eq 2
      change z 2 = q 0 at h2
      rw [hz2] at h2; linear_combination -h2
    have hw1_eq : w 1 = -q 1 := by
      have h4 := congrFun hmod_eq 4
      change z 4 = q 1 at h4
      rw [hz4] at h4; linear_combination -h4
    have hf_eq : Y₀ (.graph i₀) (x, q) = z 0 + q 0 * z 1 := by
      have h0 := congrFun hmod_eq 0
      have h1 := congrFun hmod_eq 1
      change z 0 = Y₀ (.graph i₀) (x, q) - q 0 * fderiv ℂ (fun q' => Y₀ (.graph i₀) (x, q')) q (Pi.single 0 1) at h0
      change z 1 = fderiv ℂ (fun q' => Y₀ (.graph i₀) (x, q')) q (Pi.single 0 1) at h1
      linear_combination -(h0 + q 0 * h1)
    refine ⟨hw0_eq, hw1_eq, ?_⟩
    rw [← hgr_eq, hf_eq, hz0, hz1, hw1_eq]
    ring
  -- At `y = 0`, `E4₀ 0 = 0` and analytic continuation on `ball (0 : K5Dir) Rd` gives `w(0, q) = (-q 0, -q 1)`
  have hE4_0 : E4₀ 0 = 0 := by
    have h0 := (hE4inv 0 (mem_ball_self hρE)).2.2
    rw [norm_zero, mul_zero] at h0
    exact norm_le_zero_iff.mp h0
  have hw0_all : ∀ s : Fin 2, ∀ q ∈ ball (0 : K5Dir) Rd,
      Y₀ (.graphDirectionInverse i₀ s) (0, q) = -q s := by
    intro s
    have hf_an : AnalyticOnNhd ℂ (fun q : K5Dir => Y₀ (.graphDirectionInverse i₀ s) (0, q)) (ball (0 : K5Dir) Rd) :=
      fun q hq => (hAn_w s (0, q) ⟨mem_ball_self hr, hq⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hg_an : AnalyticOnNhd ℂ (fun q : K5Dir => -q s) (ball (0 : K5Dir) Rd) :=
      fun q _ => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) s).analyticAt q).neg
    have hRd_pos : 0 < Rd := by linarith
    have hev0 : (fun q : K5Dir => Y₀ (.graphDirectionInverse i₀ s) (0, q)) =ᶠ[𝓝 (0 : K5Dir)]
        fun q => -q s := by
      have h0c : ∀ s' : Fin 2, ContinuousAt (fun q : K5Dir => Y₀ (.graphDirectionInverse i₀ s') (0, q)) 0 :=
        fun s' => ((hAn_w s' (0, 0) ⟨mem_ball_self hr, mem_ball_self hRd_pos⟩).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl).continuousAt
      have h0ball : ∀ s' : Fin 2, ∀ᶠ q in 𝓝 (0 : K5Dir), ‖Y₀ (.graphDirectionInverse i₀ s') (0, q)‖ < Rd := by
        intro s'
        have hb : ∀ᶠ q in 𝓝 (0 : K5Dir), Y₀ (.graphDirectionInverse i₀ s') (0, q) ∈ Metric.ball (0 : ℂ) Rd :=
          (h0c s').eventually (by
            change Metric.ball (0 : ℂ) Rd ∈ 𝓝 (Y₀ (.graphDirectionInverse i₀ s') (0, 0))
            rw [hCDS i₀ s']
            exact isOpen_ball.mem_nhds (mem_ball_self hRd_pos))
        exact hb.mono fun q hq => mem_ball_zero_iff.mp hq
      filter_upwards [Metric.ball_mem_nhds (0 : K5Dir) hRd_pos, h0ball 0, h0ball 1] with q hq hw0 hw1
      have hk := hKey 0 (by rw [norm_zero]; linarith) (by rw [norm_zero]; linarith)
        (by rw [norm_zero, mul_zero]; exact hδ) q (mem_ball_zero_iff.mp hq)
        (by simpa [hE4_0] using hw0) (by simpa [hE4_0] using hw1)
      fin_cases s
      · simpa [hE4_0] using hk.1
      · simpa [hE4_0] using hk.2.1
    exact fun q hq => hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an
      (convex_ball (0 : K5Dir) Rd).isPreconnected (mem_ball_self hRd_pos) hev0 hq
  -- Continuity at the 4 evaluation points `![0,0], ![1,0], ![0,1], ![1,1]` yields `E4₀ y = y` near `0`
  have h4pt : ∀ q : K5Dir, ‖q‖ ≤ 1 → ∀ᶠ y in 𝓝 (0 : MPt),
      ∀ s : Fin 2, ‖Y₀ (.graphDirectionInverse i₀ s) (E4₀ y, q)‖ < Rd := by
    intro q hq1
    have hqRd : q ∈ ball (0 : K5Dir) Rd := mem_ball_zero_iff.mpr (lt_of_le_of_lt hq1 hRd)
    rw [Filter.eventually_all]
    intro s
    have hcomp_c : ContinuousAt (fun y : MPt => Y₀ (.graphDirectionInverse i₀ s) (E4₀ y, q)) 0 := by
      have hAn0 := hAn_w s (0, q) ⟨mem_ball_self hr, hqRd⟩
      have hpair : ContinuousAt (fun y : MPt => (E4₀ y, q)) 0 := hE4_cont.prodMk continuousAt_const
      exact hAn0.continuousAt.comp_of_eq hpair (Prod.ext hE4_0 rfl)
    have hval_lt : ‖Y₀ (.graphDirectionInverse i₀ s) (E4₀ 0, q)‖ < Rd := by
      rw [hE4_0, hw0_all s q hqRd, norm_neg]
      exact lt_of_le_of_lt ((norm_le_pi_norm q s).trans hq1) hRd
    have hb : ∀ᶠ y in 𝓝 (0 : MPt), Y₀ (.graphDirectionInverse i₀ s) (E4₀ y, q) ∈ Metric.ball (0 : ℂ) Rd :=
      hcomp_c.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hval_lt))
    exact hb.mono fun y hy => mem_ball_zero_iff.mp hy
  have hq00 : ‖(![0, 0] : K5Dir)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s => ?_; fin_cases s <;> simp
  have hq10 : ‖(![1, 0] : K5Dir)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s => ?_; fin_cases s <;> simp
  have hq01 : ‖(![0, 1] : K5Dir)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s => ?_; fin_cases s <;> simp
  have hq11 : ‖(![1, 1] : K5Dir)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s => ?_; fin_cases s <;> simp
  let ρy : ℝ := min (r / 3) (min (R_hit / 5) (δ / (1 + Rd)))
  have hρy : 0 < ρy := lt_min (by linarith) (lt_min (by linarith) (div_pos hδ (by linarith)))
  filter_upwards [Metric.ball_mem_nhds (0 : MPt) hρy,
    h4pt ![0, 0] hq00, h4pt ![1, 0] hq10, h4pt ![0, 1] hq01, h4pt ![1, 1] hq11] with
    y hy h00 h10 h01 h11
  have hy_lt : ‖y‖ < ρy := mem_ball_zero_iff.mp hy
  have hy_r3 : ‖y‖ < r / 3 := lt_of_lt_of_le hy_lt (min_le_left _ _)
  have hy_R5 : ‖y‖ < R_hit / 5 := lt_of_lt_of_le hy_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hy_δ : (1 + Rd) * ‖y‖ < δ := by
    have hlt : ‖y‖ < δ / (1 + Rd) := lt_of_lt_of_le hy_lt ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < 1 + Rd := by linarith
    exact (lt_div_iff₀' hpos).mp hlt
  have hv00 := (hKey y hy_r3 hy_R5 hy_δ ![0, 0] (lt_of_le_of_lt hq00 hRd) (h00 0) (h00 1)).2.2
  have hv10 := (hKey y hy_r3 hy_R5 hy_δ ![1, 0] (lt_of_le_of_lt hq10 hRd) (h10 0) (h10 1)).2.2
  have hv01 := (hKey y hy_r3 hy_R5 hy_δ ![0, 1] (lt_of_le_of_lt hq01 hRd) (h01 0) (h01 1)).2.2
  have hv11 := (hKey y hy_r3 hy_R5 hy_δ ![1, 1] (lt_of_le_of_lt hq11 hRd) (h11 0) (h11 1)).2.2
  have hE4_eq : E4₀ y = y := by
    rw [← (hEv0 y).2, (hLCN_pt y (mem_ball_zero_iff.mpr (by linarith))).1]
    funext ⟨a, b⟩
    unfold generationEvaluation
    dsimp only
    rw [hv00, hv10, hv01, hv11]
    fin_cases a <;> fin_cases b <;> simp
    ring
  rw [(hEv0 y).1]
  have hyE : y ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr (by linarith)
  calc I₀ y = I₀ (E4₀ y) := by rw [hE4_eq]
    _ = y := (hE4inv y hyE).1

/-! ### Part 5: Explicit `C_Ω` Ray Cauchy Pushforward (`fsc_rehit_cauchy_pushforward`) -/

private theorem fsc_mat2_cauchy_push {R : Type*} [CommRing R]
    (s1 s1i ds1 s2 s2i ds2 α C_li : R) (hs1 : s1 * s1i = 1) :
    let M : Matrix (Fin 2) (Fin 2) R :=
      !![s2, 0; ds2, s2i] * !![1, α; 0, C_li] * !![s1i, 0; -ds1, s1]
    s2 = M 0 0 * s1 + M 0 1 * ds1 ∧ ds2 = M 1 0 * s1 + M 1 1 * ds1 := by
  intro M
  constructor
  · simp [M]
    linear_combination -s2 * hs1
  · simp [M]
    linear_combination -ds2 * hs1

private theorem fsc_rehit_cauchy_pushforward
    (chartComp : T_5_9_rehit_chart_comparison_v1)
    (ovFactors : T_5_9_rehit_overlap_factors_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (N : ℕ) (Λ : ℂ) (C : GenerationStage N) (R : SourceStageReadout)
    (η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac ρE δ_sm R_sm rPt ρ_ray : ℝ)
    (g_off : ℂ → MetricField) (toNormal : ℂ → MPt → MPt)
    (F : ℂ × Point → Matrix Index Index ℂ) (γ : ℂ × (Point × Point × ℂ) → Point)
    (I E4 : ℂ × MPt → MPt) (dens : ℂ × MPt → ℂ)
    (M : K5Chart → ℂ × P9Pt → P9Pt) (F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (Y_base : ℂ → StoredRayTuple ℂ) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (hC : IsFiniteContactStage C) (hSrc : IsSourceStageReadout C R) (hSel : IsSourceSelectedTractor Λ C R)
    (hη_5b : 0 < η_5b) (hR_hit : 0 < R_hit) (h3RT : 3 * R_hit ≤ T_hit) (hRρ : R_hit < ρ₀)
    (hδ : 0 < δ) (hRd : 1 < Rd) (hr : 0 < r) (hrE : r ≤ ρE / 100) (hm : 0 < m)
    (hδ₁ : 0 < δ₁) (hR₁65 : R₁ ≤ 65 / 64) (hρE : 0 < ρE) (hρ_jacT : ρ_jac ≤ T_hit)
    (hρX_eq : ρX = 600 * δ₁) (hρX_jac : ρX ≤ ρ_jac) (hδ₁R : δ₁ ≤ R_hit) (h18R : 18 * δ₁ < R_hit / 5)
    (h600T : 600 * δ₁ < T_hit) (h5076T : 5076 * δ₁ ≤ T_hit) (h5084E : 5084 * δ₁ < ρE)
    (hcanonδ : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hρ₀rPt : ρ₀ ≤ rPt) (hrPtR : rPt ≤ R.pointRadius) (hρray : 0 < ρ_ray)
    (hρray_lt : ρ_ray < min δ₁ (T_hit / 4)) (hδsm_lt : δ_sm < min δ (min δ₁ (r / 4)))
    (hRsm_lt : R_sm < Rd) (hChart : ∀ i, C.chart i ⊆ k5Tube δ_sm R_sm)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) ρ₀))
    (htoNormalA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρ₀))
    (hFlat0 : ∀ x ∈ ball (0 : MPt) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x ∧ R.lift.density 0 x = 1)
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit,
      γ (0, x, v, t) = x + t • v)
    (hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
        (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart))
    (hE4A : AnalyticOnNhd ℂ E4 (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hdensA : AnalyticOnNhd ℂ dens (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (hE4Inv : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ y ∈ ball (0 : MPt) ρE,
      I (ε, E4 (ε, y)) = y ∧ E4 (ε, I (ε, y)) = y ∧ ‖E4 (ε, y)‖ ≤ 2 * ‖y‖ ∧ ‖dens (ε, y) ^ 2 - 1‖ < 1 / 2)
    (hM0 : ∀ i, ∀ z ∈ k5Tube δ Rd, M i (0, z) = generationFlatToPhysical z)
    (hLraw : L.toRawSourceOpticalLift = R.lift) (hLmet : L.metric = g_off) (hLtn : L.toNormal = toNormal)
    (hAamb : A.ambientRadius = ρ₀) (hAch : A.chartRadius = R_hit) (hAvel : A.velocityBound = 5)
    (hAtm : A.timeRadius = T_hit) (hAfr : A.frame = fun ε x => F (ε, x))
    (hAgeo : A.geodesic = fun ε x v t => γ (ε, x, v, t))
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0
      (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m)
      (fun _ ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun l _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z)⁻¹] *
          F_0 l ((ε, M l (ε, z)), u / an20ChartUnit (Y_base ε) l z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)) s)
    (hPhysBounds : ∀ l, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
      ∀ t ∈ ball (0 : ℂ) ρ_jac,
        ‖γ (q.1, hitBase (P.physicalChart l) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t)‖ < ρ₀ ∧
        ‖γ (q.1, hitBase (P.physicalChart l) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t)‖ < ρE ∧
        ‖E4 (q.1, γ (q.1, hitBase (P.physicalChart l) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t))‖ < ρE ∧
        AnalyticAt ℂ (fun s => dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart l) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, s)))) t ∧
        ‖dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart l) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t))) ^ 2 - 1‖ ≤ 1 / 2)
    (hThk : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ l, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser (Y_base ε) l false z = M l (ε, z) ∧
      storedMoser (Y_base ε) l false z ∈ launchPhysicalTube δ₁ R₁ ∧
      Y_base ε (.moserMultiplier l false) z ≠ 0 ∧
      Y_base ε (.moserMultiplier l false) z * Y_base ε (.moserMultiplier l true) z = 1)
    (hEvEq : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
      storedEval (Y_base ε) true x = I (ε, x) ∧ storedEval (Y_base ε) false x = E4 (ε, x) ∧
      Y_base ε (.density false) x = dens (ε, x) ∧ Y_base ε (.density true) x = (dens (ε, x))⁻¹)
    (hPtAll : ∀ ε ∈ ball (0 : ℂ) η_5b,
      let D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
      let Y := an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun l _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z)⁻¹] *
          F_0 l ((ε, M l (ε, z)), u / an20ChartUnit (Y_base ε) l z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)
      let O₀ := fun i j => hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit (P.physicalChart i) (P.physicalChart j)
      let φ₀ := hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let c₀ := hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart φ₀
      let Q₀ := skyFamily (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let normalized : RayTuple K5Chart :=
        (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀, launchConjugateTransition Y φ₀,
          fun _ z' => k5AlphaCLM z', an49NormalizedMultiplier Y φ₀ c₀,
          an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀),
          fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D Y ∧
      IsPushedForwardSkies D Y (generationPhysicalRay P Λ L A ε) normalized)
    (hFields : ∀ l, ∀ w ∈ k5Tube δ_sm R_sm,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l w ∧
      ‖ft2RayBase l w‖ + (2 * ρ_ray) * ‖ft2RayDir l w‖ < R_hit ∧
      (∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 l v.2.1 v.2.2 b) (0, w, t)) ∧
        R.lift.rayPoint 0 l w t = ft2RayPoint l w t ∧
        ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 l v.2.2 v.2.1 a' b') (0, w, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 l v.2) (0, w) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 l v.2 q) (0, w)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 l v.2) (0, w) ∧
      L.physicalHitTime 0 l w = 0 ∧
      L.chartToPhysical 0 l w = generationFlatToPhysical w ∧
      L.affineSlope 0 l w = generationHilbertFrameSign l)
    (hPush : ∀ l, ∀ z ∈ C.chart l,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l z ∧
      ‖ft2RayBase l z‖ < r / 4 ∧
      ∀ t ∈ ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l z τ
        R.lift.rayPoint 0 l z t = ft2RayPoint l z t ∧
        s 0 t ∈ ball (0 : ℂ) T_hit ∧
        AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε l z t) a) =
            jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l z),
              canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l z), s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε l z τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l z),
                canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l z), u))
                (s ε t) a)) :
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
    let Y : ℂ → StoredRayTuple ℂ := fun ε => an17Optics (Y_base ε)
      (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
      (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
      (fun l _ z' u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z')⁻¹] *
        F_0 l ((ε, M l (ε, z')), u / an20ChartUnit (Y_base ε) l z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z'])
      (fun l k z' => if h : Y_base ε (.multiplier l k false) z' = 0 then 1 else Units.mk0 _ h)
    let O₀ : ℂ → K5Chart → K5Chart → Set P9Pt := fun ε l k =>
      hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit (P.physicalChart l) (P.physicalChart k)
    let φ₀ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε =>
      hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
    let c₀ : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε =>
      hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart (φ₀ ε)
    let Q₀ : ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt := fun ε =>
      skyFamily (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
    let normalized : ℂ → RayTuple K5Chart := fun ε =>
      (D.chart, launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε), launchConjugateTransition (Y ε) (φ₀ ε),
        fun _ z' => k5AlphaCLM z', an49NormalizedMultiplier (Y ε) (φ₀ ε) (c₀ ε),
        an49MixSky D.pointRadius (launchPulledSky (Y ε) (Q₀ ε)) (an49PulledSkyRep (Y ε) D.chart (O₀ ε) (φ₀ ε) (Q₀ ε)),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
    IsFiniteRehitCauchyPushforward C L Y
      (fun ε => normalizedTractorCompletion (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε)) := by
  intro D Y O₀ φ₀ c₀ Q₀ normalized
  let normalized' : ℂ → RayTuple K5Chart := fun ε =>
    normalizedTractorCompletion (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε)
  let timeChange := p59RehitTimeChange P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) Y L R
  let angle := p59RehitAngle P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) L R
  let storedZ := fun ε l z' => storedMoser (Y ε) l true (L.chartToPhysical ε l z')
  let normalizedPoint := fun ε l z' t => storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε l z' t))
  let densityChange := fun ε l z' t => Y ε (.density false) (normalizedPoint ε l z' t) / L.density ε (L.rayPoint ε l z' t)
  let clockUnit := fun ε l z' => p59UnitOrOne (deriv (timeChange ε l z') (L.physicalHitTime ε l z'))
  let rootUnit := fun ε l z' => p59UnitOrOne (densityChange ε l z' (L.physicalHitTime ε l z'))
  let frameChange := fun ε l z' =>
    let t := L.physicalHitTime ε l z'
    opticalJetChange (clockUnit ε l z') (rootUnit ε l z') (deriv (densityChange ε l z') t) * L.fundamental ε l t z'
  have hLeftMoser : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ l, ∀ y ∈ k5Tube δ Rd,
      storedMoser (Y_base ε) l true (storedMoser (Y_base ε) l false y) = y := fun ε hε l y hy => by
    obtain ⟨_, _, hM⟩ := (hPtAll ε hε).1
    exact (hM l y hy).2.2.1
  refine ⟨timeChange, angle, clockUnit, rootUnit, fun i z hz => ?_⟩
  have hCi_open : IsOpen (C.chart i) := (hC.2.2.1 i).1 ▸ (hC.2.1 i i).1
  have hFC := ovFactors.1
    hSrc hSel hη_5b hRρ hm hδ₁ hρ_jacT hρX_eq hρX_jac hδ₁R hrE hcanonδ hρ₀rPt hrPtR hρray
    hδsm_lt hRsm_lt hChart htoNormalA hFlat0 hFA hγA (fun ε hε => (hHitAt ε hε).1)
    hE4A hdensA hM0 hLraw hLtn hAn
    (fun l q hq t ht => let hp := hPhysBounds l q hq t ht; ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩)
    hThk (fun ε hε x => ⟨(hEvEq ε hε x).2.1, (hEvEq ε hε x).2.2.1⟩) hLeftMoser
    hFields (fun l y hy => let hp := hPush l y hy; ⟨hp.1, hp.2.1, fun t ht => (hp.2.2 t ht).2.2.2⟩)
    i (w := fun _ => z) (fun _ => analyticAt_const) (hCi_open.mem_nhds hz)
  have hCC := chartComp hP hSel hη_5b hR_hit h3RT hRρ hδ hRd hr hrE hm hδ₁ hR₁65 hρE hρ_jacT
    hρX_eq hρX_jac hδ₁R h18R h600T h5076T h5084E hcanonδ hρray hρray_lt hδsm_lt hRsm_lt hChart
    hgA htoNormalA hFlat0 hF0 hγ0 hFA hγA hHitAt hE4A hdensA hE4Inv hM0
    hLraw hLmet hLtn hAamb hAch hAvel hAtm hAfr hAgeo hAn hPhysBounds hThk hEvEq hPtAll
    (fun l w hw => let hf := hFields l w hw
      ⟨hf.1, hf.2.1, fun t ht => ⟨(hf.2.2.1 t ht).1, (hf.2.2.1 t ht).2.1⟩,
        hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
        hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2⟩)
    hPush i hz
  refine ⟨hFC.1, hFC.2.1, ?_, ?_⟩
  · -- `C_Ω` ray Cauchy pushforward from `hFC.2.2.2.2.2`
    intro q
    have hSel_iz := hSel i z hz
    have hσ_2an : AnalyticAt ℂ (fun v : ℂ × ℂ => sourceRayDensity R.lift v.1 i z v.2) (0, 0) :=
      (hSel_iz.2.2.2.2.2.2.2.2.2 0 hSel_iz.2.2.1).1
    have hstate_an : ∀ k : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState R.lift ε i z k) 0 := by
      intro k
      fin_cases k
      · exact hσ_2an.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      · exact (jetCalc.2.1.2.1 hσ_2an).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hmul_eq : jetTrunc N (fun ε => ((frameChange ε i z).mulVec
        (finiteSourceState L.toRawSourceOpticalLift ε i z)) q) =
        ∑ k : Fin 2, jetTrunc N (fun ε => frameChange ε i z q k) *
          jetTrunc N (fun ε => finiteSourceState R.lift ε i z k) := by
      rw [hLraw]
      change jetTrunc N (fun ε => ∑ k : Fin 2, frameChange ε i z q k * finiteSourceState R.lift ε i z k) = _
      rw [jetCalc.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ fun k _ => (hFC.1 q k).fun_mul (hstate_an k)]
      exact Finset.sum_congr rfl fun k _ => jetCalc.1.2.2.2.2.2.2.1 N (hFC.1 q k) (hstate_an k)
    rw [hmul_eq]
    have hmat := hFC.2.2.2.2.2
    have hs1_inv := hFC.2.2.1
    have hq0 := congrFun (congrFun hmat q) 0
    have hq1 := congrFun (congrFun hmat q) 1
    simp only [Matrix.of_apply] at hq0 hq1
    rw [Fin.sum_univ_two]
    change _ = jetTrunc N (fun ε => frameChange ε i z q 0) * jetTrunc N (fun ε => sourceRayDensity R.lift ε i z 0) +
      jetTrunc N (fun ε => frameChange ε i z q 1) * jetTrunc N (fun ε => deriv (sourceRayDensity R.lift ε i z) 0)
    rw [hq0, hq1]
    have hpush := fsc_mat2_cauchy_push
      (jetTrunc N fun ε => sourceRayDensity R.lift ε i z 0)
      (jetTrunc N fun ε => (sourceRayDensity R.lift ε i z 0)⁻¹)
      (jetTrunc N fun ε => deriv (sourceRayDensity R.lift ε i z) 0)
      (jetTrunc N fun ε => Y ε (.cauchy i 0) (storedZ ε i z))
      (jetTrunc N fun ε => (Y ε (.cauchy i 0) (storedZ ε i z))⁻¹)
      (jetTrunc N fun ε => Y ε (.cauchy i 1) (storedZ ε i z))
      (jetTrunc N fun ε => sourceReadoutAffineOffset R ε i z (L.physicalHitTime ε i z))
      (jetTrunc N fun ε => (an20ChartUnit (Y ε) i (storedZ ε i z) * L.affineSlope ε i z)⁻¹)
      hs1_inv
    fin_cases q
    · exact hpush.1
    · exact hpush.2
  · -- Single-chart rehit comparison transferred to `normalized'` (slots 1–6 unchanged)
    obtain ⟨U, hUo, hUc, h0U, hτU, htc0, hcu, hru, hUt⟩ := hCC
    refine ⟨U, hUo, hUc, h0U, hτU, htc0, hcu, hru, fun t ht => ?_⟩
    have hq_eq : ∀ q : Fin 5,
        (fun ε => match normalized' ε with
          | (_, _, φ, _, _, Q, _, _, _, _, _) =>
            atlasCoord φ (Q (normalizedPoint ε i z t) i.2 i.1 (angle ε i z t)) i q) =
        (fun ε => match normalized ε with
          | (_, _, φ, _, _, Q, _, _, _, _, _) =>
            atlasCoord φ (Q (normalizedPoint ε i z t) i.2 i.1 (angle ε i z t)) i q) := fun _ => rfl
    have hv_eq : ∀ v : MPt,
        (fun ε => match normalized' ε with
          | (_, _, φ, α, _, Q, _, _, _, _, _) =>
            deriv (timeChange ε i z) t * skyKod φ α Q (normalizedPoint ε i z t) v i.2 i.1 (angle ε i z t) i) =
        (fun ε => match normalized ε with
          | (_, _, φ, α, _, Q, _, _, _, _, _) =>
            deriv (timeChange ε i z) t * skyKod φ α Q (normalizedPoint ε i z t) v i.2 i.1 (angle ε i z t) i) :=
      fun _ => rfl
    exact ⟨fun q => (congrArg (jetTrunc N) (hq_eq q)).trans ((hUt t ht).1 q),
      fun v => ((hUt t ht).2 v).trans (congrArg (jetTrunc N) (hv_eq v)).symm⟩

/-! ### Part 6: Concrete `W`-Free §5.9 Construction (`fsc_part1`) -/

private theorem fsc_between_open {k : ℕ} {K V : Set (GenerationParam k)}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ W : Set (GenerationParam k), IsOpen W ∧ K ⊆ W ∧ closure W ⊆ V ∧ IsCompact (closure W) := by
  obtain ⟨δ₁, hδ₁, hK₁⟩ := hK.exists_isCompact_cthickening
  obtain ⟨δ₂, hδ₂, hK₂⟩ := hK.exists_cthickening_subset_open hV hKV
  let r : ℝ := min δ₁ δ₂
  have hr : 0 < r := lt_min hδ₁ hδ₂
  refine ⟨thickening (r / 2) K, isOpen_thickening, self_subset_thickening (half_pos hr) K, ?_, ?_⟩
  · exact (closure_minimal (thickening_subset_cthickening (r / 2) K) isClosed_cthickening).trans
      ((cthickening_mono (by linarith [min_le_right δ₁ δ₂]) K).trans hK₂)
  · exact hK₁.of_isClosed_subset isClosed_closure
      ((closure_minimal (thickening_subset_cthickening (r / 2) K) isClosed_cthickening).trans
        (cthickening_mono (by linarith [min_le_left δ₁ δ₂]) K))

private def fsc_monSeq (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | N + 1 => min (fsc_monSeq f N) (f (N + 1))

private theorem fsc_monSeq_le (f : ℕ → ℝ) : ∀ N, fsc_monSeq f N ≤ f N
  | 0 => le_rfl
  | _ + 1 => min_le_right _ _

private theorem fsc_monSeq_anti (f : ℕ → ℝ) (N : ℕ) : fsc_monSeq f (N + 1) ≤ fsc_monSeq f N :=
  min_le_left _ _

private theorem fsc_monSeq_gt {f : ℕ → ℝ} {c : ℝ} (h : ∀ N, c < f N) : ∀ N, c < fsc_monSeq f N
  | 0 => h 0
  | N + 1 => lt_min (fsc_monSeq_gt h N) (h (N + 1))

private theorem fsc_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem fsc_isOpen_launchPhysicalTube (δ R : ℝ) : IsOpen (launchPhysicalTube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem fsc_isOpen_launchOverlapCore (δ R η : ℝ) (i j : K5Chart) :
    IsOpen (launchOverlapCore δ R η i j) := by
  have h1 : IsOpen {x : P9Pt | i.2 ≠ j.2 → η < ‖x 2‖} := by
    by_cases h : i.2 ≠ j.2
    · simpa [h] using isOpen_lt continuous_const (continuous_apply (2 : Fin 5)).norm
    · simp [h]
  have h2 : IsOpen {x : P9Pt | i.1 ≠ j.1 → η < ‖x 4‖} := by
    by_cases h : i.1 ≠ j.1
    · simpa [h] using isOpen_lt continuous_const (continuous_apply (4 : Fin 5)).norm
    · simp [h]
  exact (fsc_isOpen_k5Tube δ R).inter (h1.inter h2)

private theorem fsc_isOpen_an11DomainCore (δ Rd r rg a δ₁ R₁ η : ℝ) (s : StoredRayComponent) :
    IsOpen (an11DomainCore δ Rd r rg a δ₁ R₁ η s) := by
  cases s with
  | moser _ inv _ =>
      cases inv
      · exact fsc_isOpen_k5Tube δ Rd
      · exact fsc_isOpen_launchPhysicalTube δ₁ R₁
  | moserMultiplier _ _ => exact fsc_isOpen_k5Tube δ Rd
  | cauchy _ _ => exact fsc_isOpen_k5Tube δ Rd
  | contact i j _ => exact fsc_isOpen_launchOverlapCore δ Rd η i j
  | multiplier i j _ => exact fsc_isOpen_launchOverlapCore δ Rd η i j
  | hit i j _ => exact fsc_isOpen_launchOverlapCore δ Rd η i j
  | hitTime i j => exact fsc_isOpen_launchOverlapCore δ Rd η i j
  | optical i j _ _ _ => exact fsc_isOpen_launchOverlapCore δ Rd η i j
  | graph _ => exact isOpen_ball.prod isOpen_ball
  | graphBeforeEvaluation _ => exact isOpen_ball.prod isOpen_ball
  | graphDirectionInverse _ _ => exact isOpen_ball.prod isOpen_ball
  | evaluation _ _ => exact isOpen_ball
  | density _ => exact isOpen_ball
  | affine i j _ => exact (fsc_isOpen_launchOverlapCore δ Rd η i j).prod isOpen_ball

private theorem fsc_convex_k5Tube (δ R : ℝ) : Convex ℝ (k5Tube δ R) := by
  intro x hx y hy a b ha hb hab
  have hcoord : ∀ (q : Fin 5) (c : ℝ), ‖x q‖ < c → ‖y q‖ < c → ‖(a • x + b • y) q‖ < c := by
    intro q c hxq hyq
    have hle : ‖(a • x + b • y) q‖ ≤ a * ‖x q‖ + b * ‖y q‖ := by
      calc ‖(a • x + b • y) q‖ = ‖a • x q + b • y q‖ := rfl
        _ ≤ ‖a • x q‖ + ‖b • y q‖ := norm_add_le _ _
        _ = ‖a‖ * ‖x q‖ + ‖b‖ * ‖y q‖ := by rw [norm_smul, norm_smul]
        _ = a * ‖x q‖ + b * ‖y q‖ := by rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hlt : a * ‖x q‖ + b * ‖y q‖ < c := by
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * ‖x q‖ < a * c := mul_lt_mul_of_pos_left hxq hap
        have h2 : b * ‖y q‖ ≤ b * c := mul_le_mul_of_nonneg_left hyq.le hb
        calc a * ‖x q‖ + b * ‖y q‖ < a * c + b * c := add_lt_add_of_lt_of_le h1 h2
          _ = (a + b) * c := by ring
          _ = c := by rw [hab, one_mul]
    exact lt_of_le_of_lt hle hlt
  exact ⟨hcoord 0 δ hx.1 hy.1, hcoord 1 δ hx.2.1 hy.2.1, hcoord 3 δ hx.2.2.1 hy.2.2.1,
    hcoord 2 R hx.2.2.2.1 hy.2.2.2.1, hcoord 4 R hx.2.2.2.2 hy.2.2.2.2⟩

private theorem fsc_k5Tube_mono {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    k5Tube δ₁ R₁ ⊆ k5Tube δ₂ R₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
    hz.2.2.2.1.trans_le hR, hz.2.2.2.2.trans_le hR⟩

private theorem fsc_ft2RayBase_norm_lt {δ R : ℝ} (hδ : 0 < δ) (hR : R ≤ 2)
    (i : K5Chart) {w : P9Pt} (hw : w ∈ k5Tube δ R) : ‖ft2RayBase i w‖ < 3 * δ := by
  refine (pi_norm_lt_iff (by linarith)).mpr fun u => ?_
  unfold ft2RayBase ft2Coord
  split_ifs
  · calc ‖w 0 + w 4 * w 3‖ ≤ ‖w 0‖ + ‖w 4 * w 3‖ := norm_add_le _ _
      _ = ‖w 0‖ + ‖w 4‖ * ‖w 3‖ := by rw [norm_mul]
      _ < δ + 2 * δ := by
          have h1 : ‖w 4‖ * ‖w 3‖ ≤ 2 * ‖w 3‖ :=
            mul_le_mul_of_nonneg_right (hw.2.2.2.2.le.trans hR) (norm_nonneg _)
          linarith [hw.1, hw.2.2.1]
      _ = 3 * δ := by ring
  · linarith [hw.2.1]
  · rw [norm_neg]; linarith [hw.2.2.1]
  · rw [norm_zero]; linarith

private theorem fsc_ft2RayDir_norm_lt {δ R : ℝ} (hR : R < 2)
    (i : K5Chart) {w : P9Pt} (hw : w ∈ k5Tube δ R) : ‖ft2RayDir i w‖ < 4 := by
  have hs : ‖ft2Sign i‖ = 1 := by unfold ft2Sign; split_ifs <;> simp
  unfold ft2RayDir
  rw [norm_smul, hs, one_mul]
  refine (pi_norm_lt_iff (by norm_num)).mpr fun u => ?_
  unfold ft2Coord
  split_ifs
  · rw [norm_mul]
    have h2 : ‖w 2‖ < 2 := hw.2.2.2.1.trans hR
    have h4 : ‖w 4‖ < 2 := hw.2.2.2.2.trans hR
    nlinarith [norm_nonneg (w 2), norm_nonneg (w 4)]
  · rw [norm_neg]; linarith [hw.2.2.2.2]
  · rw [norm_neg]; linarith [hw.2.2.2.1]
  · simp

private theorem fsc_ft2HitTime_norm_lt {δ R : ℝ} (hδ : 0 < δ) (hR : R ≤ 2)
    (i j : K5Chart) {z : P9Pt} (hz : z ∈ supplementTubeOverlap δ R i j) :
    ‖ft2HitTime i j z‖ < 3 * δ := by
  have hs : ‖ft2Sign i‖ = 1 := by unfold ft2Sign; split_ifs <;> simp
  have hpt : ft2RayPoint j (k5Transition i j z) 0 = ft2RayBase j (k5Transition i j z) := by
    unfold ft2RayPoint; simp
  unfold ft2HitTime
  rw [hpt, norm_mul, hs, one_mul]
  exact (norm_le_pi_norm (ft2RayBase j (k5Transition i j z)) _).trans_lt
    (fsc_ft2RayBase_norm_lt hδ hR j hz.2.2)

private theorem fsc_supplementOverlap_subset_launchOverlapCore
    {δ_sm R_sm δ Rd η : ℝ} (hδ : δ_sm ≤ δ) (hR : R_sm ≤ Rd)
    (hη0 : 0 < η) (hRinv : R_sm < η⁻¹) (i j : K5Chart) :
    supplementTubeOverlap δ_sm R_sm i j ⊆ launchOverlapCore δ Rd η i j := by
  intro z ⟨hzT, hzOv, hwT⟩
  refine ⟨fsc_k5Tube_mono hδ hR hzT, ?_, ?_⟩
  · intro h2
    have hne : z 2 ≠ 0 := hzOv.2 h2
    have htr2 : k5Transition i j z 2 = (z 2)⁻¹ := by
      unfold k5Transition
      simp only [h2, ↓reduceIte]
      by_cases h1 : i.1 = j.1
      · simp [h1, k5FlipKappa]
      · simp [h1, k5FlipPi, k5FlipKappa]
    have hlt : ‖z 2‖⁻¹ < η⁻¹ := by
      have h := hwT.2.2.2.1
      rw [htr2, norm_inv] at h
      exact h.trans hRinv
    exact (inv_lt_inv₀ (norm_pos_iff.mpr hne) hη0).mp hlt
  · intro h1
    have hne : z 4 ≠ 0 := hzOv.1 h1
    have htr4 : k5Transition i j z 4 = (z 4)⁻¹ := by
      unfold k5Transition
      by_cases h2 : i.2 = j.2
      · simp [h1, h2, k5FlipPi]
      · simp [h1, h2, k5FlipPi, k5FlipKappa]
    have hlt : ‖z 4‖⁻¹ < η⁻¹ := by
      have h := hwT.2.2.2.2
      rw [htr4, norm_inv] at h
      exact h.trans hRinv
    exact (inv_lt_inv₀ (norm_pos_iff.mpr hne) hη0).mp hlt

private theorem fsc_restrict_normalDev {k N : ℕ} {a : GenerationInput k}
    {U₀ U₁ : Set (GenerationParam k)} {η_5b η₁ ρ₀ r₁ ρg Kg Tg : ℝ}
    {g_raw g_off : GenerationParam k → ℂ → MetricField}
    {fromNormal toNormal : GenerationParam k → ℂ → MPt → MPt}
    {rawGeodesic : GenerationParam k → ℂ → Point → Point → ℂ → Point}
    {formalMetric : GenerationParam k → FormalNormalMetric.Metric (JetAlgebra N)}
    (hU₀o : IsOpen U₀) (hUsub : U₀ ⊆ U₁) (hη_pos : 0 < η_5b) (hη_le : η_5b ≤ η₁)
    (hρ_pos : 0 < ρ₀) (hρ_le : ρ₀ ≤ r₁)
    (hDev : IsOffshellNormalDev a U₁ η₁ r₁ ρg Kg Tg g_raw g_off fromNormal toNormal
      rawGeodesic formalMetric) :
    IsOffshellNormalDev a U₀ η_5b ρ₀ ρg Kg Tg g_raw g_off fromNormal toNormal
      rawGeodesic formalMetric := by
  obtain ⟨_, _, _, hρg, hKg, hTg, hgA, hfnA, htnA, hflat, hrad, hjet⟩ := hDev
  have hsub : (U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ ball (0 : Point) ρ₀ ⊆
      (U₁ ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) r₁ :=
    prod_mono (prod_mono hUsub (ball_subset_ball hη_le)) (ball_subset_ball hρ_le)
  refine ⟨hU₀o, hη_pos, hρ_pos, hρg, hKg, hTg,
    fun i j => (hgA i j).mono hsub, hfnA.mono hsub, htnA.mono hsub,
    fun p hp x hx => hflat p (hUsub hp) x (ball_subset_ball hρ_le hx),
    fun p hp ε hε => ?_, fun p hp => ?_⟩
  · obtain ⟨hMRN, hfn0, htn0, hinv, hpb⟩ := hrad p (hUsub hp) ε (ball_subset_ball hη_le hε)
    exact ⟨⟨hρ_pos, hMRN.2.1, fun x hx => hMRN.2.2 x (ball_subset_ball hρ_le hx)⟩,
      hfn0, htn0, fun x hx => hinv x (ball_subset_ball hρ_le hx),
      fun x hx i j => hpb x (ball_subset_ball hρ_le hx) i j⟩
  · obtain ⟨hFM, hGeo, hExp, hZero, hDer, hRic, hTay⟩ := hjet p (hUsub hp)
    exact ⟨hFM, hGeo,
      fun x hx q => hExp x (ball_subset_ball (min_le_min_right Kg hρ_le) hx) q,
      hZero, hDer, fun x hx i j => hRic x (ball_subset_ball hρ_le hx) i j, hTay⟩

private theorem fsc_restrict_hitFlow {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {U₀ U₂ : Set (GenerationParam k)} {η_5b η₂ ρ₀ R_hit T_hit : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    (hU₀o : IsOpen U₀) (hUsub : U₀ ⊆ U₂) (hη_pos : 0 < η_5b) (hη_le : η_5b ≤ η₂)
    (hHF : IsOffshellHitFlow P a U₂ η₂ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr) :
    IsOffshellHitFlow P a U₀ η_5b ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr := by
  obtain ⟨_, _, hR, h3RT, hRρ, hFA, hγA, hAA, hMS, hF0, hγ0, hAt⟩ := hHF
  have hΩsub : U₀ ×ˢ ball (0 : ℂ) η_5b ⊆ U₂ ×ˢ ball (0 : ℂ) η₂ :=
    prod_mono hUsub (ball_subset_ball hη_le)
  exact ⟨hU₀o, hη_pos, hR, h3RT, hRρ,
    fun i j => (hFA i j).mono (prod_mono hΩsub subset_rfl),
    hγA.mono (prod_mono hΩsub subset_rfl),
    fun l m => (hAA l m).mono (prod_mono hΩsub subset_rfl),
    fun i => (hMS i).mono fun w hw => ⟨hΩsub hw.1, hw.2⟩,
    fun p hp => hF0 p (hUsub hp),
    fun p hp => hγ0 p (hUsub hp),
    fun q hq => hAt q (hΩsub hq)⟩

private theorem fsc_fderiv_k5AlphaCLM (x v w : P9Pt) :
    fderiv ℂ k5AlphaCLM x v w = v 2 * w 1 + v 3 * w 4 := by
  let p0 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0
  let p1 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1
  let p2 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2
  let p3 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3
  let p4 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4
  have h0 : HasFDerivAt (fun _ : P9Pt => p0) (0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) x :=
    hasFDerivAt_const p0 x
  have h1 : HasFDerivAt (fun z : P9Pt => z 2 • p1) (p2.smulRight p1) x :=
    p2.hasFDerivAt.smul_const p1
  have h2 : HasFDerivAt (fun z : P9Pt => z 3 • p4) (p3.smulRight p4) x :=
    p3.hasFDerivAt.smul_const p4
  have hsum : HasFDerivAt k5AlphaCLM ((0 + p2.smulRight p1) + p3.smulRight p4) x :=
    (h0.add h1).add h2
  rw [hsum.fderiv]
  change (0 : ℂ) + v 2 * w 1 + v 3 * w 4 = v 2 * w 1 + v 3 * w 4
  rw [zero_add]

private theorem fsc_k5Alpha_nondeg (x v : P9Pt)
    (hv0 : k5AlphaCLM x v = 0)
    (hv : ∀ w : P9Pt, k5AlphaCLM x w = 0 → formDeriv k5AlphaCLM x v w = 0) :
    v = 0 := by
  have hform : ∀ w : P9Pt, formDeriv k5AlphaCLM x v w =
      (v 2 * w 1 + v 3 * w 4) - (w 2 * v 1 + w 3 * v 4) := fun w => by
    unfold formDeriv; rw [fsc_fderiv_k5AlphaCLM, fsc_fderiv_k5AlphaCLM]
  have hα : ∀ w : P9Pt, k5AlphaCLM x w = w 0 + x 2 * w 1 + x 3 * w 4 := fun w => by
    simp [k5AlphaCLM]
  have hv2 : v 2 = 0 := by
    have h := hv ![-x 2, 1, 0, 0, 0] (by rw [hα]; simp)
    rw [hform] at h; simpa using h
  have hv1 : v 1 = 0 := by
    have h := hv ![0, 0, 1, 0, 0] (by rw [hα]; simp)
    rw [hform] at h; simpa using h
  have hv4 : v 4 = 0 := by
    have h := hv ![0, 0, 0, 1, 0] (by rw [hα]; simp)
    rw [hform] at h; simpa using h
  have hv3 : v 3 = 0 := by
    have h := hv ![-x 3, 0, 0, 0, 1] (by rw [hα]; simp)
    rw [hform] at h; simpa using h
  have hv0' : v 0 = 0 := by
    rw [hα] at hv0; rw [hv1, hv4, mul_zero, mul_zero, add_zero, add_zero] at hv0; exact hv0
  funext q; fin_cases q <;> assumption

private theorem fsc_hitBase_flatToPhys_norm_lt {δ R : ℝ} (hδ : 0 < δ) (hR : R ≤ 2)
    (c : Bool × Bool) {w : P9Pt} (hw : w ∈ k5Tube δ R) :
    ‖hitBase c (generationFlatToPhysical w)‖ < 3 * δ := by
  refine (pi_norm_lt_iff (by linarith)).mpr fun u => ?_
  unfold hitBase generationFlatToPhysical
  split_ifs
  · rw [norm_zero]; linarith
  · simp only [Matrix.cons_val_zero, norm_neg]; linarith [hw.2.2.1]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hw.2.1]
  · simp only [Matrix.cons_val_two]
    calc ‖w 0 + w 4 * w 3‖ ≤ ‖w 0‖ + ‖w 4 * w 3‖ := norm_add_le _ _
      _ = ‖w 0‖ + ‖w 4‖ * ‖w 3‖ := by rw [norm_mul]
      _ < δ + 2 * δ := by
          have h1 : ‖w 4‖ * ‖w 3‖ ≤ 2 * ‖w 3‖ :=
            mul_le_mul_of_nonneg_right (hw.2.2.2.2.le.trans hR) (norm_nonneg _)
          linarith [hw.1, hw.2.2.1]
      _ = 3 * δ := by ring

private theorem fsc_flatToPhys_analyticAt (z : P9Pt) :
    AnalyticAt ℂ generationFlatToPhysical z := by
  refine AnalyticAt.pi fun q => ?_
  have hp : ∀ r : Fin 5, AnalyticAt ℂ (fun x : P9Pt => x r) z := fun r =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) r).analyticAt z
  fin_cases q
  · exact (hp 3).neg
  · exact hp 1
  · exact (hp 0).fun_add ((hp 4).fun_mul (hp 3))
  · exact (hp 2).neg
  · exact (hp 4).neg

private theorem fsc_moser_flat {k : ℕ} {P : GenerationPresentation}
    {Ω_m C : Set (GenerationParam k × ℂ)} {ρ₀ R_hit nR dR δ Rd : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt}
    {μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ}
    (hP : IsGenerationPresentation P)
    (hMoser : IsOffshellMoserSupply P Ω_m C (fun q => g_off q.1 q.2) F_hit nR dR M μ)
    {p : GenerationParam k} (hpΩ : (p, (0 : ℂ)) ∈ Ω_m)
    (hR_hit : 0 < R_hit) (hRρ : R_hit < ρ₀)
    (hg0 : ∀ x ∈ ball (0 : Point) ρ₀, g_off p 0 x = FixedTangent.metric)
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F_hit ((p, 0), x) = 1)
    (hδ : 0 < δ) (hδn : δ ≤ nR) (hRd : 1 < Rd) (hRdd : Rd ≤ dR) :
    ∀ i, ∀ z ∈ k5Tube δ Rd, M i ((p, 0), z) = generationFlatToPhysical z := by
  have hToP : P.toPhysical = fun _ => generationFlatToPhysical := hP.2.2.2.2.1
  obtain ⟨δ_P, R_P, hδ_P, hR_P, hPres⟩ := hP.2.2.2.2.2.2
  let δ_t : ℝ := min (min δ δ_P) (R_hit / 4)
  let R_t : ℝ := min (min Rd R_P) (3 / 2)
  have hδ_t : 0 < δ_t := lt_min (lt_min hδ hδ_P) (by linarith)
  have hR_t : 1 < R_t := lt_min (lt_min hRd hR_P) (by norm_num)
  have hR_t2 : R_t ≤ 2 := (min_le_right _ _).trans (by norm_num)
  let V : Set P9Pt := k5Tube δ_t R_t
  have hVo : IsOpen V := fsc_isOpen_k5Tube δ_t R_t
  have hV_sub : V ⊆ k5Tube δ Rd :=
    fsc_k5Tube_mono ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_left _ _))
  have hV_subP : V ⊆ k5Tube δ_P R_P :=
    fsc_k5Tube_mono ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_right _ _))
  have hV_subN : V ⊆ k5Tube nR dR := hV_sub.trans (fsc_k5Tube_mono hδn hRdd)
  have h0V : (0 : P9Pt) ∈ V := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hδ_t, show (0 : ℝ) < R_t by linarith]
  obtain ⟨flow, field, hflow⟩ := hMoser.2.2.2.2.2.2.2.2 (p, 0) hpΩ
  intro i
  let α := hilbertForm (g_off p 0) (fun y => F_hit ((p, 0), y)) P.physicalChart
  let physicalForm : P9Pt → P9Pt →L[ℂ] ℂ := fun w =>
    (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp (fderiv ℂ (P.toPhysical i) w)
  have hPF_V : ∀ w ∈ V, physicalForm w = k5AlphaCLM w := by
    intro w hw
    have hb_lt : ‖hitBase (P.physicalChart i) (P.toPhysical i w)‖ < R_hit := by
      rw [hToP]
      calc ‖hitBase (P.physicalChart i) (generationFlatToPhysical w)‖
          < 3 * δ_t := fsc_hitBase_flatToPhys_norm_lt hδ_t hR_t2 (P.physicalChart i) hw
        _ ≤ 3 * (R_hit / 4) := by linarith [min_le_right (min δ δ_P) (R_hit / 4)]
        _ < R_hit := by linarith
    have hb_R : hitBase (P.physicalChart i) (P.toPhysical i w) ∈ ball (0 : Point) R_hit :=
      mem_ball_zero_iff.mpr hb_lt
    have hb_ρ : hitBase (P.physicalChart i) (P.toPhysical i w) ∈ ball (0 : Point) ρ₀ :=
      ball_subset_ball hRρ.le hb_R
    have hα_eq : α i (P.toPhysical i w) =
        hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i (P.toPhysical i w) := by
      unfold α hilbertForm hilbertCovec canonDir
      simp only [hF0 _ hb_R, hg0 _ hb_ρ]
    change (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp (fderiv ℂ (P.toPhysical i) w) = k5AlphaCLM w
    rw [hα_eq]
    exact ((hPres i).2 w (hV_subP hw)).2.2
  have hM_on_V : ∀ z ∈ V, M i ((p, 0), z) = generationFlatToPhysical z := by
    intro z hz
    obtain ⟨hfl0, hfl1, hflIcc⟩ := hflow i z (hV_subN hz)
    let γ : ℝ → P9Pt := fun s => flow i s z
    have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := fun t ht =>
      (hflIcc t ht).2.1.continuousAt.continuousWithinAt
    let S : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' {z}
    have hS_cl : IsClosed S :=
      hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, hfl0⟩
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
    let t₀ : ℝ := sSup S
    have ht₀S : t₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
    have hγt₀ : γ t₀ = z := ht₀S.2
    have hmem_nhds : γ ⁻¹' V ∈ 𝓝[Icc (0 : ℝ) 1] t₀ :=
      hγ_cont t₀ ht₀S.1 (hVo.mem_nhds (by rw [hγt₀]; exact hz))
    obtain ⟨ε₀, hε₀, hε₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp hmem_nhds
    let K : Set ℝ := Icc (0 : ℝ) 1 ∩ ball t₀ ε₀
    have hK_conv : Convex ℝ K := (convex_Icc (0 : ℝ) 1).inter (convex_ball t₀ ε₀)
    have ht₀K : t₀ ∈ K := ⟨ht₀S.1, mem_ball_self hε₀⟩
    have hK_deriv0 : ∀ s ∈ K, HasDerivWithinAt γ 0 K s := by
      intro s hs
      have huV : γ s ∈ V := hε₀_sub ⟨hs.2, hs.1⟩
      have hspec := hflIcc s hs.1
      let form : P9Pt → P9Pt →L[ℂ] ℂ := fun w => k5AlphaCLM w + (s : ℂ) • (physicalForm w - k5AlphaCLM w)
      have hform_ev : form =ᶠ[𝓝 (γ s)] k5AlphaCLM :=
        Filter.eventually_of_mem (hVo.mem_nhds huV) fun w hw => by
          show k5AlphaCLM w + (s : ℂ) • (physicalForm w - k5AlphaCLM w) = k5AlphaCLM w
          rw [hPF_V w hw, sub_self, smul_zero, add_zero]
      have hform_at : form (γ s) = k5AlphaCLM (γ s) := hform_ev.self_of_nhds
      have hfd_eq : fderiv ℂ form (γ s) = fderiv ℂ k5AlphaCLM (γ s) := hform_ev.fderiv_eq
      have hfield0 : field i s (γ s) = 0 := by
        refine fsc_k5Alpha_nondeg (γ s) (field i s (γ s)) ?_ ?_
        · rw [← hform_at]; exact hspec.2.2.1
        · intro v hv
          have hv' : form (γ s) v = 0 := by rw [hform_at]; exact hv
          have h1 := hspec.2.2.2 v hv'
          have h2 : formDeriv form (γ s) (field i s (γ s)) v =
              formDeriv k5AlphaCLM (γ s) (field i s (γ s)) v := by
            unfold formDeriv; rw [hfd_eq]
          rw [h2] at h1
          change formDeriv k5AlphaCLM (γ s) (field i s (γ s)) v =
            -(physicalForm (γ s) - k5AlphaCLM (γ s)) v at h1
          rw [hPF_V (γ s) huV, sub_self] at h1
          exact h1.trans (by simp)
      have hd : HasDerivAt γ 0 s := by rw [← hfield0]; exact hspec.2.1
      exact hd.hasDerivWithinAt
    have hK_const : ∀ s ∈ K, γ s = z := by
      intro s hs
      have hm := hK_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hK_deriv0
        (fun _ _ => norm_zero.le) ht₀K hs
      rw [zero_mul] at hm
      have h0 : γ s - γ t₀ = 0 := norm_le_zero_iff.mp hm
      exact (sub_eq_zero.mp h0).trans hγt₀
    have ht₀1 : t₀ = 1 := by
      by_contra hne
      have hlt : t₀ < 1 := lt_of_le_of_ne ht₀S.1.2 hne
      let t₁ : ℝ := min 1 (t₀ + ε₀ / 2)
      have ht₁K : t₁ ∈ K := by
        refine ⟨⟨le_min zero_le_one (by linarith [ht₀S.1.1]), min_le_left _ _⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_right 1 (t₀ + ε₀ / 2), lt_min hlt (show t₀ < t₀ + ε₀ / 2 by linarith)]
      have ht₁S : t₁ ∈ S := ⟨ht₁K.1, hK_const t₁ ht₁K⟩
      have hle : t₁ ≤ t₀ := le_csSup hS_bdd ht₁S
      have hgt : t₀ < t₁ := lt_min hlt (by linarith)
      linarith
    have h1S : (1 : ℝ) ∈ S := by rw [← ht₀1]; exact ht₀S
    have hγ1 : flow i 1 z = z := h1S.2
    rw [← hfl1, hγ1, hToP]
  have hM_an : AnalyticOnNhd ℂ (fun z : P9Pt => M i ((p, 0), z)) (k5Tube δ Rd) := fun z hz =>
    (hMoser.2.2.2.2.1 i ((p, 0), z) ⟨hpΩ, fsc_k5Tube_mono hδn hRdd hz⟩).comp
      (f := fun w : P9Pt => ((p, (0 : ℂ)), w)) (analyticAt_const.prod analyticAt_id)
  have hF_an : AnalyticOnNhd ℂ generationFlatToPhysical (k5Tube δ Rd) := fun z _ =>
    fsc_flatToPhys_analyticAt z
  have hev : (fun z : P9Pt => M i ((p, 0), z)) =ᶠ[𝓝 (0 : P9Pt)] generationFlatToPhysical :=
    Filter.eventually_of_mem (hVo.mem_nhds h0V) hM_on_V
  exact hM_an.eqOn_of_preconnected_of_eventuallyEq hF_an
    (fsc_convex_k5Tube δ Rd).isPreconnected (hV_sub h0V) hev

private structure FscStageData (k N : ℕ) where
  δ_c : ℝ
  R_c : ℝ
  rPt_c : ℝ
  rDir_c : ℝ
  η_c : ℝ
  ρ₀_c : ℝ
  η_5b : ℝ
  ρ₀ : ℝ
  R_hit : ℝ
  T_hit : ℝ
  ρg : ℝ
  Kg : ℝ
  Tg : ℝ
  δ : ℝ
  Rd : ℝ
  r : ℝ
  rg : ℝ
  aff : ℝ
  δ₁ : ℝ
  R₁ : ℝ
  η_ov : ℝ
  m : ℝ
  ρ : ℝ
  ρX : ℝ
  ρ_jac : ℝ
  r_ode : ℝ
  ρE : ℝ
  g_off : GenerationParam k → ℂ → MetricField
  fromNormal : GenerationParam k → ℂ → MPt → MPt
  toNormal : GenerationParam k → ℂ → MPt → MPt
  rawGeodesic : GenerationParam k → ℂ → Point → Point → ℂ → Point
  F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ
  γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point
  A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ
  formalMetric : GenerationParam k → FormalNormalMetric.Metric (JetAlgebra N)
  I : (GenerationParam k × ℂ) × MPt → MPt
  E4 : (GenerationParam k × ℂ) × MPt → MPt
  dens : (GenerationParam k × ℂ) × MPt → ℂ
  M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt
  Y_j : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  Z_j : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  F_0 : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  Y_base : GenerationParam k → ℂ → StoredRayTuple ℂ
  ρ_ray : ℝ
  δ_big : ℝ
  R_big : ℝ
  δ_target : ℝ
  R_target : ℝ

private def FscStageData.D {k N : ℕ} (d : FscStageData k N) : GenerationDomains :=
  an11Domains d.δ d.Rd d.r d.rg d.aff d.δ₁ d.R₁ d.η_ov d.m

private def FscStageData.Y {k N : ℕ} (P : GenerationPresentation) (d : FscStageData k N)
    (p : GenerationParam k) (ε : ℂ) : StoredRayTuple ℂ :=
  let X := an20Ray P.physicalChart (fun x => d.F_hit ((p, ε), x))
    (fun x v t => d.γ_hit ((p, ε), x, v, t)) (d.Y_base p ε) d.ρX
  let τ := an49HypHitTime P.physicalChart (fun x => d.F_hit ((p, ε), x))
    (fun x v t => d.γ_hit ((p, ε), x, v, t)) d.ρ (d.Y_base p ε)
  let Fu : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ := fun i _ z u =>
    !![(1 : ℂ), 0; 0, (an20ChartUnit (d.Y_base p ε) i z)⁻¹] *
      d.F_0 i (((p, ε), d.M i ((p, ε), z)), u / an20ChartUnit (d.Y_base p ε) i z) *
      !![(1 : ℂ), 0; 0, an20ChartUnit (d.Y_base p ε) i z]
  let cu : K5Chart → K5Chart → P9Pt → ℂˣ := fun i j z =>
    if h : d.Y_base p ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h
  an17Optics (d.Y_base p ε) X τ Fu cu

private def FscStageData.normalized {k N : ℕ} (P : GenerationPresentation) (d : FscStageData k N)
    (p : GenerationParam k) (ε : ℂ) : RayTuple K5Chart :=
  let Yε := d.Y P p ε
  let O₀ : K5Chart → K5Chart → Set P9Pt := fun i j =>
    hitOverlap (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
      d.T_hit d.R_hit (P.physicalChart i) (P.physicalChart j)
  let φ₀ : K5Chart → K5Chart → P9Pt → P9Pt :=
    hitTransition (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
      d.T_hit d.R_hit P.physicalChart
  let c₀ : K5Chart → K5Chart → P9Pt → ℂ :=
    hitContactScale (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
      d.T_hit P.physicalChart φ₀
  let Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt :=
    skyFamily (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
      d.T_hit d.R_hit P.physicalChart
  (d.D.chart, launchConjugateOverlap Yε d.D.chart O₀ φ₀,
    launchConjugateTransition Yε φ₀, fun _ z => k5AlphaCLM z,
    an49NormalizedMultiplier Yε φ₀ c₀,
    an49MixSky d.D.pointRadius (launchPulledSky Yε Q₀)
      (an49PulledSkyRep Yε d.D.chart O₀ φ₀ Q₀),
    fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)

private def FscStageProp {k N : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E₀ : Sec5ExecutionTranscript k) (U U₀ : Set (GenerationParam k)) (d : FscStageData k N) : Prop :=
  0 < d.δ_target ∧ 1 < d.R_target ∧
  0 < d.ρ_ray ∧ d.ρ_ray < d.ρ₀_c ∧ d.ρ_ray < min d.δ₁ (d.T_hit / 4) ∧ 8 * d.ρ_ray < d.R_hit / 2 ∧
  0 < d.δ_big ∧ d.δ_big ≤ d.δ_c ∧ 3 * d.δ_big < d.R_hit ∧
  1 < d.R_big ∧ d.R_big ≤ d.R_c ∧ d.R_big < 2 ∧
  d.δ_target < d.δ_big ∧ d.δ_target < min d.δ (min d.δ₁ (d.r / 4)) ∧
  3 * d.δ_target < d.r / 4 ∧ 3 * d.δ_target < d.R_hit / 2 ∧
  3 * d.δ_target < min d.ρ_ray (d.T_hit / 4) ∧
  d.R_target < d.R_big ∧ d.R_target < d.Rd ∧ d.R_target < d.R₁ ∧ d.R_target < d.η_ov⁻¹ ∧
  0 < d.rPt_c ∧ d.ρ₀ ≤ d.rPt_c ∧ 0 < d.η_5b ∧
  0 < d.δ ∧ 1 < d.Rd ∧ 0 < d.r ∧ d.r ≤ d.ρE / 100 ∧ d.r ≤ d.ρ₀ ∧ d.r ≤ d.Kg ∧
  0 < d.aff ∧ 0 < d.m ∧ 0 < d.δ₁ ∧ 1 < d.R₁ ∧ d.R₁ ≤ 65 / 64 ∧ 0 < d.η_ov ∧ d.η_ov < 1 ∧
  0 < d.ρE ∧ 0 < d.ρ_jac ∧ d.ρ_jac ≤ d.T_hit ∧ 0 < d.r_ode ∧ d.r_ode ≤ d.ρ_jac / 2 ∧
  d.ρ = 200 * d.δ₁ ∧ d.ρX = 600 * d.δ₁ ∧ d.ρX ≤ d.ρ_jac ∧ 300 * d.δ₁ ≤ d.r_ode ∧
  d.δ₁ ≤ d.R_hit ∧ 18 * d.δ₁ < d.R_hit / 5 ∧ 40 * d.δ₁ < d.R_hit ∧
  600 * d.δ₁ < d.T_hit ∧ 5076 * d.δ₁ ≤ d.T_hit ∧ 5084 * d.δ₁ < d.ρE ∧
  (∀ c, launchPhysicalTube d.δ₁ d.R₁ ⊆ canonChart d.R_hit c) ∧
  (∀ c, launchPhysicalTube d.δ₁ d.R₁ ⊆ canonChart d.δ₁ c) ∧
  HasCommonSkyBuffer d.D ∧
  (∀ s, StoredSkyCore s ⊆ d.D.core s) ∧
  (∀ p ∈ U₀, d.rPt_c ≤ (E₀.readout N p).pointRadius ∧ d.Rd ≤ (E₀.readout N p).directionRadius ∧
    d.r ≤ (E₀.readout N p).pointRadius) ∧
  (∀ p ∈ U₀, ∀ x ∈ ball (0 : MPt) d.ρ₀, (E₀.readout N p).lift.density 0 x = 1) ∧
  (∀ p ∈ U,
    (∀ i, ∀ w ∈ k5Tube d.δ_c d.R_c,
      ball (0 : ℂ) d.ρ₀_c ⊆ (E₀.readout N p).rayDomain i w ∧
      (∀ t ∈ ball (0 : ℂ) d.ρ₀_c,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
          (E₀.readout N p).lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
        (E₀.readout N p).lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
        (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
          (E₀.readout N p).lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
        jetTrunc N (fun ε =>
          metricPair ((E₀.readout N p).lift.auxMetric ε
              ((E₀.readout N p).lift.rayPoint ε i w t))
            (deriv ((E₀.readout N p).lift.rayPoint ε i w) t)
            (deriv ((E₀.readout N p).lift.rayPoint ε i w) t)) = 0 ∧
        ∀ m' : Index, jetTrunc N (fun ε =>
          deriv (fun s => deriv ((E₀.readout N p).lift.rayPoint ε i w) s m') t +
            christoffelAction ((E₀.readout N p).lift.auxMetric ε)
              ((E₀.readout N p).lift.rayPoint ε i w t)
              (deriv ((E₀.readout N p).lift.rayPoint ε i w) t)
              (deriv ((E₀.readout N p).lift.rayPoint ε i w) t) m') = 0)) ∧
    ∀ i j, ∀ z ∈ (E₀.stage N p).overlap i j,
      (E₀.readout N p).lift.hitTime 0 i j z = ft2HitTime i j z) ∧
  IsOffshellNormalDev a U₀ d.η_5b d.ρ₀ d.ρg d.Kg d.Tg (fun p => (E₀.readout N p).lift.rawMetric)
    d.g_off d.fromNormal d.toNormal d.rawGeodesic d.formalMetric ∧
  IsOffshellHitFlow P a U₀ d.η_5b d.ρ₀ d.R_hit d.T_hit d.g_off d.F_hit d.γ_hit d.A_tr ∧
  (∀ p ∈ U₀, ∀ i, ∀ z ∈ k5Tube d.δ d.Rd, d.M i ((p, 0), z) = generationFlatToPhysical z) ∧
  (∀ p ∈ U₀, IsFiniteStoredCauchySection N (d.Y P p) (d.normalized P p)) ∧
  (∀ p ∈ U₀, ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 d.D (fun _ => d.Y P p) s) ∧
  (∀ i a' b', AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
    ((d.Y_j i v)⁻¹ * d.Z_j i v) a' b')
    (((U₀ ×ˢ ball (0 : ℂ) d.η_5b) ×ˢ launchPhysicalTube d.δ₁ d.R₁) ×ˢ ball (0 : ℂ) d.ρ_jac)) ∧
  (∀ i a' b', AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
    d.F_0 i v a' b')
    (((U₀ ×ˢ ball (0 : ℂ) d.η_5b) ×ˢ launchPhysicalTube d.δ₁ d.R₁) ×ˢ ball (0 : ℂ) d.r_ode)) ∧
  AnalyticOnNhd ℂ d.E4 ((U₀ ×ˢ ball (0 : ℂ) d.η_5b) ×ˢ ball (0 : MPt) d.ρE) ∧
  AnalyticOnNhd ℂ d.dens ((U₀ ×ˢ ball (0 : ℂ) d.η_5b) ×ˢ ball (0 : MPt) d.ρE) ∧
  (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) d.η_5b, ∀ y ∈ ball (0 : MPt) d.ρE,
    d.I ((p, ε), d.E4 ((p, ε), y)) = y ∧ d.E4 ((p, ε), d.I ((p, ε), y)) = y ∧
    ‖d.E4 ((p, ε), y)‖ ≤ 2 * ‖y‖ ∧ ‖d.dens ((p, ε), y) ^ 2 - 1‖ < 1 / 2) ∧
  (∀ i, ∀ q ∈ (U₀ ×ˢ ball (0 : ℂ) d.η_5b) ×ˢ launchPhysicalTube d.δ₁ d.R₁,
    let η_phys : ℂ → Point := fun t =>
      d.γ_hit (q.1, hitBase (P.physicalChart i) q.2,
        canonDir (fun x => d.F_hit (q.1, x)) (P.physicalChart i) q.2, t)
    let Φ_phys : ℂ → ℂ := fun t => d.dens (q.1, d.E4 (q.1, η_phys t))
    let M_jac : ℂ → Fin 2 → Fin 2 → ℂ := fun t => (d.Y_j i (q, t))⁻¹ * d.Z_j i (q, t)
    (∀ t ∈ ball (0 : ℂ) d.ρ_jac,
      ‖η_phys t‖ < d.ρ₀ ∧ ‖η_phys t‖ < d.ρE ∧ ‖d.E4 (q.1, η_phys t)‖ < d.ρE ∧
      AnalyticAt ℂ Φ_phys t ∧ ‖(Φ_phys t) ^ 2 - 1‖ ≤ 1 / 2 ∧
      (d.Y_j i (q, t)).det ≠ 0 ∧ (matDeriv 1 M_jac t).det ≠ 0 ∧
      metricPair (d.g_off q.1.1 q.1.2 (η_phys t)) (deriv η_phys t) (deriv η_phys t) = 0 ∧
      opticalPotential M_jac t =
        (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (d.g_off q.1.1 q.1.2)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (d.g_off q.1.1 q.1.2))
          (η_phys t))) (deriv η_phys t) (deriv η_phys t)) ∧
    (∀ (a_u : ℂ), a_u ≠ 0 → ∀ (r_u : ℝ),
      0 < r_u → r_u ≤ ‖a_u‖ * d.ρX / 2 →
      IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
        (opticalPotential (fun u => M_jac (an32Time Φ_phys d.ρX a_u u)))
        (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * d.F_0 i (q, u / a_u) * !![(1 : ℂ), 0; 0, a_u]))) ∧
  (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) d.η_5b, ∀ i, ∀ z ∈ thickening d.m (k5Tube d.δ d.Rd),
    storedMoser (d.Y_base p ε) i false z = d.M i ((p, ε), z) ∧
    storedMoser (d.Y_base p ε) i false z ∈ launchPhysicalTube d.δ₁ d.R₁ ∧
    d.Y_base p ε (.moserMultiplier i false) z ≠ 0 ∧
    d.Y_base p ε (.moserMultiplier i false) z * d.Y_base p ε (.moserMultiplier i true) z = 1) ∧
  (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) d.η_5b, ∀ x,
    storedEval (d.Y_base p ε) true x = d.I ((p, ε), x) ∧
    storedEval (d.Y_base p ε) false x = d.E4 ((p, ε), x) ∧
    d.Y_base p ε (.density false) x = d.dens ((p, ε), x) ∧
    d.Y_base p ε (.density true) x = (d.dens ((p, ε), x))⁻¹) ∧
  (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) d.η_5b, ∀ i j, ∀ z ∈ thickening d.m (launchOverlapCore d.δ d.Rd d.η_ov i j),
    (i.2 ≠ j.2 → 1 / 2 < ‖d.M i ((p, ε), z) 3‖) ∧
    (i.1 ≠ j.1 → 1 / 2 < ‖d.M i ((p, ε), z) 4‖) ∧
    d.Y_base p ε (.multiplier i j false) z ≠ 0 ∧
    d.Y_base p ε (.multiplier i j false) z * d.Y_base p ε (.multiplier i j true) z = 1 ∧
    storedMoser (d.Y_base p ε) j false (storedPoint (d.Y_base p ε) i j z) =
      hitTransition (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
        d.T_hit d.R_hit P.physicalChart i j (storedMoser (d.Y_base p ε) i false z)) ∧
  (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) d.η_5b,
    let Yε := d.Y P p ε
    let O₀ : K5Chart → K5Chart → Set P9Pt := fun i j =>
      hitOverlap (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
        d.T_hit d.R_hit (P.physicalChart i) (P.physicalChart j)
    let φ₀ : K5Chart → K5Chart → P9Pt → P9Pt :=
      hitTransition (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
        d.T_hit d.R_hit P.physicalChart
    let c₀ : K5Chart → K5Chart → P9Pt → ℂ :=
      hitContactScale (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
        d.T_hit P.physicalChart φ₀
    let physical := generationRayTupleWithFrame P (ε * a.label p) (d.g_off p ε)
      (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
      (fun x v t => d.A_tr ((p, ε), x, v, t)) d.R_hit d.T_hit
    IsHoloAtlas 5 d.D.chart (launchConjugateOverlap Yε d.D.chart O₀ φ₀)
      (launchConjugateTransition Yε φ₀) ∧
    (∀ i j, launchConjugateOverlap Yε d.D.chart O₀ φ₀ i j ⊆
      launchOverlapCore d.δ d.Rd d.η_ov i j) ∧
    (∀ i j, ∀ z ∈ launchConjugateOverlap Yε d.D.chart O₀ φ₀ i j,
      launchConjugateTransition Yε φ₀ i j z = storedPoint Yε i j z ∧
      an49NormalizedMultiplier Yε φ₀ c₀ i j z = Yε (.multiplier i j false) z) ∧
    IsPrescribedMoser P (generationRayForms physical) d.D Yε ∧
    IsLaunchChartNormalization P d.D Yε physical (d.normalized P p ε) ∧
    IsPrescribedAuxiliaryMetric d.D Yε (d.g_off p ε) ∧
    IsStoredRayGeometry d.D Yε (d.normalized P p ε) ∧
    IsLaunchFreshStoredOptics P d.D Yε (d.normalized P p ε) (d.g_off p ε) ∧
    IsActualCentralStorage d.D Yε (d.normalized P p ε) ∧
    IsPushedForwardSkies d.D Yε physical (d.normalized P p ε) ∧
    IsConjugateNormalizedOverlaps d.D Yε physical (d.normalized P p ε) ∧
    CentralDirectionStorage Yε ∧
    CentralHitTimeStorage d.D Yε)

private theorem fsc_build_stage
    (finSec : T_5_9_offshell_finite_section_v1)
    (hitFlow : T_5_9_offshell_hit_flow_v1)
    (moserFlow : T_5_9_offshell_moser_flow_v1)
    (normalDev : T_5_9_offshell_normal_dev_v1)
    (opticsGeom : T_5_9_offshell_optics_geom_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E₀ : Sec5ExecutionTranscript k} {U U₀ : Set (GenerationParam k)}
    (hP : IsP59RepairPresentation P) (ha : IsGenerationInput a)
    (hclU : closure U ⊆ a.base)
    (hFamV2 : HasFamilyUniformSec5TranscriptV2 P a E₀)
    (hU₀o : IsOpen U₀) (hretU₀ : a.retained ⊆ U₀) (hclU₀U : closure U₀ ⊆ U) (hKU₀ : IsCompact (closure U₀))
    (N : ℕ)
    (hStageEx : ∃ (δ R rPt rDir η ρ₀ : ℝ),
      0 < ρ₀ ∧
      IsFamilyUniformStageData P a U δ R rPt rDir η (fun p => (E₀.stage N p, E₀.readout N p)) ∧
      ∀ p ∈ U,
        FT14LightStageChartFit (E₀.stage N p) rPt rDir ρ₀ ∧
        (∀ i, ∀ w ∈ k5Tube δ R,
          ball (0 : ℂ) ρ₀ ⊆ (E₀.readout N p).rayDomain i w ∧
          ‖w 2‖ < rDir ∧ ‖w 4‖ < rDir ∧
          ‖ft2RayBase i w‖ + (2 * ρ₀) * ‖ft2RayDir i w‖ < rPt ∧
          (∀ t ∈ ball (0 : ℂ) ρ₀,
            (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
              (E₀.readout N p).lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
            (E₀.readout N p).lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
            (E₀.readout N p).lift.rayDir 0 i w t = (w 2, w 4) ∧
            (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
              (E₀.readout N p).lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
            jetTrunc N (fun ε =>
              metricPair ((E₀.readout N p).lift.auxMetric ε
                  ((E₀.readout N p).lift.rayPoint ε i w t))
                (deriv ((E₀.readout N p).lift.rayPoint ε i w) t)
                (deriv ((E₀.readout N p).lift.rayPoint ε i w) t)) = 0 ∧
            ∀ m' : Index, jetTrunc N (fun ε =>
              deriv (fun s => deriv ((E₀.readout N p).lift.rayPoint ε i w) s m') t +
                christoffelAction ((E₀.readout N p).lift.auxMetric ε)
                  ((E₀.readout N p).lift.rayPoint ε i w t)
                  (deriv ((E₀.readout N p).lift.rayPoint ε i w) t)
                  (deriv ((E₀.readout N p).lift.rayPoint ε i w) t) m') = 0) ∧
          ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
            IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀)
              (ft14LightStageOptPot (E₀.readout N p).lift q.1 i q.2)
              (fun t => (E₀.readout N p).lift.fundamental q.1 i t q.2)) ∧
        ∀ i j, ∀ z ∈ (E₀.stage N p).overlap i j,
          (E₀.readout N p).lift.hitTime 0 i j z = ft2HitTime i j z) :
    ∃ d : FscStageData k N, FscStageProp P a E₀ U U₀ d := by
  obtain ⟨δ_c, R_c, rPt_c, rDir_c, η_c, ρ₀_c, hρ₀_c, hStageN, hCan⟩ := hStageEx
  have hδ_c : 0 < δ_c := hStageN.2.2.1
  have hR_c : 1 < R_c := hStageN.2.2.2.1
  have hrPt_c : 0 < rPt_c := hStageN.2.2.2.2.2.1
  have hrDir_c : 1 < rDir_c := hStageN.2.2.2.2.2.2.1
  have hStageRad : ∀ p ∈ U, rPt_c ≤ (E₀.readout N p).pointRadius ∧
      rDir_c ≤ (E₀.readout N p).directionRadius := hStageN.2.2.2.2.2.2.2.2.2.1
  have hStageDens : ∀ p ∈ U, ∀ x ∈ ball (0 : MPt) rPt_c,
      residue N ((E₀.stage N p).density x) = 1 ∧ (E₀.readout N p).lift.density 0 x = 1 :=
    hStageN.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨U₁, η₁, r₁, ρg, Kg, Tg, g_off, fromNormal, toNormal, rawGeodesic, formalMetric,
    hU₁o, hclU₀U₁, hclU₁U, _hKU₁, hr₁le, hDev⟩ :=
    normalDev hP ha hFamV2.1.1 hFamV2.2.2.1 hU₀o hKU₀ hclU₀U hStageN
  obtain ⟨U_mid, hU_mido, hclU₀Mid, hclMidU₁, hKMid⟩ := fsc_between_open hKU₀ hU₁o hclU₀U₁
  obtain ⟨U₂, hU₂o, hclMidU₂, hclU₂U₁, hKU₂⟩ := fsc_between_open hKMid hU₁o hclMidU₁
  have hU₁base : U₁ ⊆ a.base := subset_closure.trans (hclU₁U.trans (subset_closure.trans hclU))
  have ⟨_, hη₁, hr₁, _, hKg_pos, _, hgA_1, _, _, hflat_1, hrad_1, _⟩ := hDev
  obtain ⟨η₂, ρ₀, R_hit, T_hit, F_hit, γ_hit, A_tr, hη₂, hη₂le, hρ₀, hρ₀le, hHF⟩ :=
    hitFlow hP.1 ha hU₁o hU₂o hKU₂ hclU₂U₁ hU₁base hη₁ hr₁ hgA_1
      (fun p hp x hx => (hflat_1 p hp x hx).1)
      (fun p hp ε hε => (hrad_1 p hp ε hε).1)
  have hU₂U₁ : U₂ ⊆ U₁ := subset_closure.trans hclU₂U₁
  have hgA_2 : ∀ i j, AnalyticOnNhd ℂ
      (fun v : (GenerationParam k × ℂ) × Point => g_off v.1.1 v.1.2 v.2 i j)
      ((U₂ ×ˢ ball (0 : ℂ) η₂) ×ˢ ball (0 : Point) ρ₀) :=
    fun i j => (hgA_1 i j).mono (prod_mono (prod_mono hU₂U₁ (ball_subset_ball hη₂le))
      (ball_subset_ball hρ₀le))
  have hC_mid : IsCompact (closure U_mid ×ˢ {(0 : ℂ)}) := hKMid.prod isCompact_singleton
  have hC_sub : closure U_mid ×ˢ {(0 : ℂ)} ⊆ U₂ ×ˢ ball (0 : ℂ) η₂ :=
    prod_mono hclMidU₂ (singleton_subset_iff.mpr (mem_ball_self hη₂))
  obtain ⟨Ω_m, nR, dR, M, μ, hΩ_mSub, hMoser⟩ :=
    moserFlow P (U₂ ×ˢ ball (0 : ℂ) η₂) (closure U_mid ×ˢ {(0 : ℂ)}) ρ₀ R_hit
      (fun q => g_off q.1 q.2) F_hit hP.1 (hU₂o.prod isOpen_ball) hC_mid hC_sub hρ₀ hHF.2.2.1
      (fun q hq =>
        let hMRN := (hrad_1 q.1 (hU₂U₁ hq.1) q.2 (ball_subset_ball hη₂le hq.2)).1
        ⟨⟨hρ₀, hMRN.2.1, fun x hx => hMRN.2.2 x (ball_subset_ball hρ₀le hx)⟩,
          (hHF.2.2.2.2.2.2.2.2.2.2.2 q hq).1.2.2.2.2.2.1⟩)
      hgA_2 hHF.2.2.2.2.2.1
  obtain ⟨η_5b, δ, Rd, r, rg, aff, δ₁, R₁, η_ov, m, ρ, ρX, ρ_jac, r_ode, ρE,
    I, E4, dens, Y_j, Z_j, F_0, Y_base,
    hη_5b, hη_le, hU₀m, hδ, hδn, hRd1, hRddR, _hRd54, hRdCap,
    hr, _hrrg, hrE, hrPt, _hrmE, haff, hm, hδ₁, hR₁1, hR₁65, hη0, hη1, _hηm,
    hρE, hρ_jac, hρ_jacT, hr_ode, hr_ode2, hρ_eq, hρX_eq, hρX_jac, h300,
    hδ₁R, h18R, h40R, h600T, h5076T, h5084E, hcanonR, hcanonδ,
    hBuf, hSkyCore, _hAllAn, hSliceAn, hMjac_an, hF0_an, hE4A, hdensA, hE4inv,
    hPhysAll, hThk, hEvEq, hOv, hPtAll⟩ :=
    opticsGeom P hP.1 a ha U₀ U_mid U₂ hU₀o hretU₀ hclU₀Mid hKU₀ hU_mido hclMidU₂ hKMid
      η₂ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr hHF hgA_2
      (fun p hp ε hε => (hrad_1 p (hU₂U₁ hp) ε (ball_subset_ball hη₂le hε)).1.2.1)
      Ω_m nR dR M μ hΩ_mSub hMoser (min rPt_c (min (R_hit / 5) Kg)) rDir_c
      (lt_min hrPt_c (lt_min (div_pos hHF.2.2.1 (by norm_num)) hKg_pos)) hrDir_c
  have hU₀U₂ : U₀ ⊆ U₂ := subset_closure.trans (hclU₀Mid.trans (subset_closure.trans hclMidU₂))
  have hU₀U₁ : U₀ ⊆ U₁ := hU₀U₂.trans hU₂U₁
  have hU₀U : U₀ ⊆ U := subset_closure.trans hclU₀U
  have hDev0 := fsc_restrict_normalDev hU₀o hU₀U₁ hη_5b (hη_le.trans hη₂le) hρ₀ hρ₀le hDev
  have hHF0 := fsc_restrict_hitFlow hU₀o hU₀U₂ hη_5b hη_le hHF
  have hR_hit : 0 < R_hit := hHF0.2.2.1
  have h3RT : 3 * R_hit ≤ T_hit := hHF0.2.2.2.1
  have hRρ : R_hit < ρ₀ := hHF0.2.2.2.2.1
  have hT_hit : 0 < T_hit := by linarith
  have hr_rPt : r ≤ rPt_c := hrPt.trans (min_le_left _ _)
  have hr_R5 : r ≤ R_hit / 5 := hrPt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_Kg : r ≤ Kg := hrPt.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_ρ₀ : r ≤ ρ₀ := by linarith
  have hρ₀_rPt : ρ₀ ≤ rPt_c := hρ₀le.trans hr₁le
  let ρ_ray : ℝ := min (ρ₀_c / 2) (min (δ₁ / 2) (min (T_hit / 5) (R_hit / 20)))
  have hρ_ray : 0 < ρ_ray := lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hρ_ray_c : ρ_ray < ρ₀_c := (min_le_left _ _).trans_lt (by linarith)
  have hρ_ray_δ₁ : ρ_ray < δ₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hρ_ray_T4 : ρ_ray < T_hit / 4 :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hρ_ray_R : 8 * ρ_ray < R_hit / 2 := by
    have h : ρ_ray ≤ R_hit / 20 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  let δ_big : ℝ := min δ_c (R_hit / 4)
  have hδ_big : 0 < δ_big := lt_min hδ_c (by linarith)
  have hδ_big_c : δ_big ≤ δ_c := min_le_left _ _
  have h3δ_big : 3 * δ_big < R_hit := by linarith [min_le_right δ_c (R_hit / 4)]
  let R_big : ℝ := min R_c (3 / 2)
  have hR_big : 1 < R_big := lt_min hR_c (by norm_num)
  have hR_big_c : R_big ≤ R_c := min_le_left _ _
  have hR_big_2 : R_big < 2 := (min_le_right _ _).trans_lt (by norm_num)
  let δ_target : ℝ := min (δ_big / 2) (min (δ / 2) (min (δ₁ / 2)
    (min (r / 16) (min (R_hit / 8) (min (ρ_ray / 4) (T_hit / 16))))))
  have hδ_target : 0 < δ_target :=
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
      (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith))))))
  have hη_inv : 1 < η_ov⁻¹ := one_lt_inv_iff₀.mpr ⟨hη0, hη1⟩
  let R_cap : ℝ := min R_big (min Rd (min R₁ η_ov⁻¹))
  have hR_cap : 1 < R_cap := lt_min hR_big (lt_min hRd1 (lt_min hR₁1 hη_inv))
  let R_target : ℝ := (1 + R_cap) / 2
  have hR_target1 : 1 < R_target := by dsimp only [R_target]; linarith
  have hR_target_lt : R_target < R_cap := by dsimp only [R_target]; linarith
  let d : FscStageData k N :=
    { δ_c := δ_c, R_c := R_c, rPt_c := rPt_c, rDir_c := rDir_c, η_c := η_c, ρ₀_c := ρ₀_c
      η_5b := η_5b, ρ₀ := ρ₀, R_hit := R_hit, T_hit := T_hit, ρg := ρg, Kg := Kg, Tg := Tg
      δ := δ, Rd := Rd, r := r, rg := rg, aff := aff, δ₁ := δ₁, R₁ := R₁, η_ov := η_ov, m := m
      ρ := ρ, ρX := ρX, ρ_jac := ρ_jac, r_ode := r_ode, ρE := ρE
      g_off := g_off, fromNormal := fromNormal, toNormal := toNormal, rawGeodesic := rawGeodesic
      F_hit := F_hit, γ_hit := γ_hit, A_tr := A_tr, formalMetric := formalMetric
      I := I, E4 := E4, dens := dens, M := M, Y_j := Y_j, Z_j := Z_j, F_0 := F_0, Y_base := Y_base
      ρ_ray := ρ_ray, δ_big := δ_big, R_big := R_big, δ_target := δ_target, R_target := R_target }
  have hMoserFlat : ∀ p ∈ U₀, ∀ i, ∀ z ∈ k5Tube δ Rd, M i ((p, 0), z) = generationFlatToPhysical z :=
    fun p hp => fsc_moser_flat hP.1 hMoser (hU₀m ⟨hp, mem_ball_self hη_5b⟩) hR_hit hRρ
      (fun x hx => (hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).1)
      (hHF0.2.2.2.2.2.2.2.2.2.1 p hp) hδ hδn hRd1 hRddR
  have hFinSec : ∀ p ∈ U₀, IsFiniteStoredCauchySection N (d.Y P p) (d.normalized P p) := by
    intro p hp
    have hε_in : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (q : ℂ × E),
        AnalyticAt ℂ (fun v : ℂ × E => ((p, v.1), v.2)) q :=
      fun _ => (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
    have hε_in2 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (q : (ℂ × E) × ℂ),
        AnalyticAt ℂ (fun v : (ℂ × E) × ℂ => (((p, v.1.1), v.1.2), v.2)) q :=
      fun _ => ((analyticAt_const.prod (analyticAt_fst.comp analyticAt_fst)).prod
        (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd
    exact finSec P hP.1 N (a.label p) η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac r_ode ρE
      (g_off p) (fun v => F_hit ((p, v.1), v.2)) (fun v => γ_hit ((p, v.1), v.2))
      (fun v => E4 ((p, v.1), v.2)) (fun v => dens ((p, v.1), v.2))
      (fun i v => M i ((p, v.1), v.2))
      (fun i v => Y_j i (((p, v.1.1), v.1.2), v.2))
      (fun i v => Z_j i (((p, v.1.1), v.1.2), v.2))
      (fun i v => F_0 i (((p, v.1.1), v.1.2), v.2))
      (Y_base p)
      hη_5b hR_hit h3RT hRρ hδ hRd1 hr haff hm hδ₁ hR₁1 hR₁65 hη0 hη1 hρE hρ_jac hρ_jacT hr_ode hr_ode2
      hρ_eq hρX_eq hρX_jac h300 hδ₁R h18R h600T h5084E hcanonR hcanonδ
      (fun a' b' v hv => (hDev0.2.2.2.2.2.2.1 a' b' ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × Point => ((p, w.1), w.2)) (hε_in v))
      (hDev0.2.2.2.2.2.2.2.2.2.2.2 p hp).2.2.2.2.2.1
      (hHF0.2.2.2.2.2.2.2.2.2.1 p hp)
      (hHF0.2.2.2.2.2.2.2.2.2.2.1 p hp)
      (fun a' b' v hv => (hHF0.2.2.2.2.2.1 a' b' ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × Point => ((p, w.1), w.2)) (hε_in v))
      (fun v hv => (hHF0.2.2.2.2.2.2.1 ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × (Point × Point × ℂ) => ((p, w.1), w.2)) (hε_in v))
      (fun ε hε => ⟨(hHF0.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hp, hε⟩).1,
        (hHF0.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hp, hε⟩).2.2⟩)
      (fun v hv => (hE4A ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (hε_in v))
      (fun v hv => (hdensA ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (hε_in v))
      (fun i a' b' v hv => (hMjac_an i a' b' (((p, v.1.1), v.1.2), v.2) ⟨⟨⟨hp, hv.1.1⟩, hv.1.2⟩, hv.2⟩).comp
        (f := fun w : (ℂ × P9Pt) × ℂ => (((p, w.1.1), w.1.2), w.2)) (hε_in2 v))
      (fun i a' b' v hv => (hF0_an i a' b' (((p, v.1.1), v.1.2), v.2) ⟨⟨⟨hp, hv.1.1⟩, hv.1.2⟩, hv.2⟩).comp
        (f := fun w : (ℂ × P9Pt) × ℂ => (((p, w.1.1), w.1.2), w.2)) (hε_in2 v))
      (hSliceAn p hp)
      (fun i q hq => hPhysAll i ((p, q.1), q.2) ⟨⟨hp, hq.1⟩, hq.2⟩)
      (fun ε hε => hThk p hp ε hε)
      (fun ε hε x => ⟨(hEvEq p hp ε hε x).2.1, (hEvEq p hp ε hε x).2.2.1⟩)
      (fun ε hε => hOv p hp ε hε)
      (fun ε hε => let hpt := hPtAll p hp ε hε; ⟨hpt.1, hpt.2.1, hpt.2.2.1⟩)
  refine ⟨d, hδ_target, hR_target1, hρ_ray, hρ_ray_c, lt_min hρ_ray_δ₁ hρ_ray_T4, hρ_ray_R,
    hδ_big, hδ_big_c, h3δ_big, hR_big, hR_big_c, hR_big_2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hrPt_c, hρ₀_rPt, hη_5b, hδ, hRd1, hr, hrE, hr_ρ₀, hr_Kg, haff, hm, hδ₁, hR₁1, hR₁65, hη0, hη1,
    hρE, hρ_jac, hρ_jacT, hr_ode, hr_ode2, hρ_eq, hρX_eq, hρX_jac, h300,
    hδ₁R, h18R, h40R, h600T, h5076T, h5084E, hcanonR, hcanonδ,
    hBuf, hSkyCore,
    fun p hp => ⟨(hStageRad p (hU₀U hp)).1, hRdCap.trans (hStageRad p (hU₀U hp)).2,
      hr_rPt.trans (hStageRad p (hU₀U hp)).1⟩,
    fun p hp x hx => (hStageDens p (hU₀U hp) x (ball_subset_ball hρ₀_rPt hx)).2,
    fun p hp => ⟨fun i w hw => let h := (hCan p hp).2.1 i w hw
      ⟨h.1, fun t ht => let ht' := h.2.2.2.2.1 t ht
        ⟨ht'.1, ht'.2.1, ht'.2.2.2.1, ht'.2.2.2.2.1, ht'.2.2.2.2.2⟩⟩,
      (hCan p hp).2.2⟩,
    hDev0, hHF0, hMoserFlat, hFinSec, hSliceAn, hMjac_an, hF0_an, hE4A, hdensA, hE4inv,
    hPhysAll, hThk, hEvEq, hOv, hPtAll⟩
  · exact (min_le_left _ _).trans_lt (by linarith)
  · refine lt_min ?_ (lt_min ?_ ?_)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
    · exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))).trans_lt (by linarith)
  · have h : δ_target ≤ r / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  · have h : δ_target ≤ R_hit / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith
  · refine lt_min ?_ ?_
    · have h : δ_target ≤ ρ_ray / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      linarith
    · have h : δ_target ≤ T_hit / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      linarith
  · exact hR_target_lt.trans_le (min_le_left _ _)
  · exact hR_target_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · exact hR_target_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact hR_target_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

private theorem fsc_part1_stage_witness
    (hProp54 : T_5_4_normal_tractor_prolongation_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (hJointMet : T_6_3_launch_joint_finite_metric_from_storage)
    (hGermTaylor : T_6_3_amplitude_metric_entry_germ_eq_of_taylor)
    (hCoeffRec : T_a_3_coeff_records_complex)
    (hUniq : T_a_4_formal_marked_normal_uniqueness)
    (hRing : T_6_jet_trunc_ring_hom)
    (hRem : T_6_jet_trunc_of_remainder)
    (hCoeffTrunc : T_6_jet_coeff_trunc_formula)
    (physTrans : T_5_9_finite_physical_transport_v1)
    (rehitComp : T_5_9_rehit_optical_comparison_v1)
    (chartComp : T_5_9_rehit_chart_comparison_v1)
    (ovFactors : T_5_9_rehit_overlap_factors_v1)
    (srcHit : T_5_9_source_to_physical_hit_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E₀ : Sec5ExecutionTranscript k} {U U₀ : Set (GenerationParam k)}
    (hP : IsP59RepairPresentation P)
    (hU₀U : U₀ ⊆ U) (hU₀base : U₀ ⊆ a.base)
    (d : ∀ N, FscStageData k N) (hd : ∀ N, FscStageProp P a E₀ U U₀ (d N))
    (δ_mon R_mon : ℕ → ℝ)
    (hmon : ∀ N, 0 < δ_mon N ∧ 1 < R_mon N ∧ δ_mon (N + 1) ≤ δ_mon N ∧ R_mon (N + 1) ≤ R_mon N)
    (hδle : ∀ N, δ_mon N ≤ (d N).δ_target) (hRle : ∀ N, R_mon N ≤ (d N).R_target)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (hFdom : ∀ N p, F.domain N p = (d N).D)
    (hFXdef : ∀ N p s x, F.X N p s x = jetTrunc N (fun ε => (d N).Y P p ε s x))
    (hFMdef : ∀ N p, F.formalMetric N p = (d N).formalMetric p)
    (hFamV2 : HasFamilyUniformSec5TranscriptV2 P a E)
    (hReadEq : E.readout = E₀.readout)
    (hChartSub : ∀ N p i, (E.stage N p).chart i ⊆ k5Tube (δ_mon N) (R_mon N))
    (hOvSub : ∀ N p i j, (E.stage N p).overlap i j ⊆ supplementTubeOverlap (δ_mon N) (R_mon N) i j)
    (hOv0 : ∀ N p i j, (E.stage N p).overlap i j ⊆ (E₀.stage N p).overlap i j)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ U₀) :
    HasCommonSkyBuffer (F.domain N p) ∧
    IsFiniteGenerationMetric N (a.label p) (a.input p) (F.formalMetric N p) ∧
    ∃ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      IsFiniteSixComponentProlongationWitness P a E F N p L A normalized' Y ∧
      IsFiniteRehitCauchyPushforward (E.stage N p) L Y normalized' ∧
      (∀ i, ∀ z ∈ (E.stage N p).chart i,
        let x := ft2RayBase i z
        z ∈ (F.domain N p).chart i ∧
        x ∈ ball (0 : MPt) (F.domain N p).pointRadius ∧
        (E.readout N p).lift.rayPoint 0 i z 0 = x ∧
        L.physicalHitTime 0 i z = 0 ∧
        L.chartToPhysical 0 i z = generationFlatToPhysical z ∧
        L.affineSlope 0 i z = generationHilbertFrameSign i ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2) (0, z) ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, z) ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => L.projectedVelocityScale v.1 i v.2) (0, z) ∧
        AnalyticAt ℂ (fun v : ℂ × MPt => L.toNormal v.1 v.2) (0, x) ∧
        L.toNormal 0 x = x ∧
        (∀ b c : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L.metric v.1 v.2 b c) (0, x) ∧
          AnalyticAt ℂ (fun v : ℂ × MPt => A.frame v.1 v.2 b c) (0, x)) ∧
        L.chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser (Y 0) i false) := by
  have hD := hd N
  obtain ⟨hδt_pos, hRt_gt1, hρray_pos, hρray_c, hρray_min, h8ρray,
    hδbig_pos, hδbig_c, h3δbig, hRbig_gt1, hRbig_c, hRbig_2,
    hδt_big, hδt_min, h3δt_r4, h3δt_R2, h3δt_min,
    hRt_big, hRt_Rd, hRt_R1, hRt_ηinv,
    hrPt_pos, hρ₀_rPt, hη_5b, hδ, hRd1, hr, hrE, hr_ρ₀, hr_Kg, haff, hm, hδ₁, hR₁1, hR₁65, hη0, hη1,
    hρE, hρ_jac, hρ_jacT, hr_ode, hr_ode2, hρ_eq, hρX_eq, hρX_jac, h300,
    hδ₁R, h18R, h40R, h600T, h5076T, h5084E, hcanonR, hcanonδ,
    hBuf, _hSkyCore, hRad, hDens0, hCan, hDev0, hHF0, hMoserFlat, hFinSec, hSliceAn,
    hMjac_an, hF0_an, hE4A, hdensA, hE4inv, hPhysAll, hThk, hEvEq, hOv, hPtAll⟩ := hD
  have hp_base : p ∈ a.base := hU₀base hp
  have hp_U : p ∈ U := hU₀U hp
  have hδsm_pos : 0 < δ_mon N := (hmon N).1
  have hRsm_gt1 : 1 < R_mon N := (hmon N).2.1
  have hδsm_le : δ_mon N ≤ (d N).δ_target := hδle N
  have hRsm_le : R_mon N ≤ (d N).R_target := hRle N
  have hδsm_big : δ_mon N < (d N).δ_big := hδsm_le.trans_lt hδt_big
  have hRsm_big : R_mon N < (d N).R_big := hRsm_le.trans_lt hRt_big
  have hRsm_Rd : R_mon N < (d N).Rd := hRsm_le.trans_lt hRt_Rd
  have hRsm_R1 : R_mon N < (d N).R₁ := hRsm_le.trans_lt hRt_R1
  have hRsm_ηinv : R_mon N < (d N).η_ov⁻¹ := hRsm_le.trans_lt hRt_ηinv
  have hRsm_2 : R_mon N < 2 := hRsm_big.trans hRbig_2
  have hδsm_min : δ_mon N < min (d N).δ (min (d N).δ₁ ((d N).r / 4)) := hδsm_le.trans_lt hδt_min
  have hR_hit : 0 < (d N).R_hit := hHF0.2.2.1
  have h3RT : 3 * (d N).R_hit ≤ (d N).T_hit := hHF0.2.2.2.1
  have hRρ : (d N).R_hit < (d N).ρ₀ := hHF0.2.2.2.2.1
  have hT_hit : 0 < (d N).T_hit := by linarith
  have hρray_T : (d N).ρ_ray < (d N).T_hit :=
    (hρray_min.trans_le (min_le_right _ _)).trans (by linarith)
  have hC_stage : IsFiniteContactStage (E.stage N p) :=
    (hFamV2.1.1.1.2.2.2 p hp_base).1 N
  have hStrictV2 : IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (E.stage N p) (E.readout N p) :=
    (hFamV2.1.2 p hp_base N).1
  have hCorr := hStrictV2.1
  have hR_read : IsSourceStageReadout (E.stage N p) (E.readout N p) := hCorr.1
  have hRawOpt : IsRawFiniteOpticalReadout (E.stage N p) (E.readout N p).pointRadius
      (E.readout N p).directionRadius (E.readout N p).lift (E.readout N p).rayDomain := hCorr.2.1
  have hSel : IsSourceSelectedTractor (a.label p) (E.stage N p) (E.readout N p) := hCorr.2.2.1
  have hAff : IsSourceAffineOverlap (E.stage N p) (E.readout N p) := hCorr.2.2.2.1
  have hAn : IsAnalyticSourceReadout (E.stage N p) (E.readout N p) := (hFamV2.2.1 p hp_base N).1
  have hMulV2 : IsStrictSourceContactMultiplierV2 (E.stage N p) (E.readout N p) := hStrictV2.2.1
  have hSelV2 : IsStrictSourceSelectedTractorV2 (a.label p) (E.stage N p) (E.readout N p) := hStrictV2.2.2.1
  have hAffV2 : IsStrictSourceAffineOverlapV2 (a.label p) (E.stage N p) (E.readout N p) := hStrictV2.2.2.2
  have hR_eq : E.readout N p = E₀.readout N p := congrFun (congrFun hReadEq N) p
  have hRad' := hRad p hp
  have hDens0' := hDens0 p hp
  have hCan' := hCan p hp_U
  have hDev_p := hDev0.2.2.2.2.2.2.2.2.2.2.2 p hp
  have hε_in : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] (q : ℂ × E'),
      AnalyticAt ℂ (fun v : ℂ × E' => ((p, v.1), v.2)) q :=
    fun _ => (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
  have hε_in2 : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] (q : (ℂ × E') × ℂ),
      AnalyticAt ℂ (fun v : (ℂ × E') × ℂ => (((p, v.1.1), v.1.2), v.2)) q :=
    fun _ => ((analyticAt_const.prod (analyticAt_fst.comp analyticAt_fst)).prod
      (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd
  have hg_an_p : ∀ a' b' : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => (d N).g_off p v.1 v.2 a' b')
      (ball (0 : ℂ) (d N).η_5b ×ˢ ball (0 : Point) (d N).ρ₀) := fun a' b' v hv =>
    (hDev0.2.2.2.2.2.2.1 a' b' ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
      (f := fun w : ℂ × Point => ((p, w.1), w.2)) (hε_in v)
  have htn_an_p : AnalyticOnNhd ℂ (fun v : ℂ × MPt => (d N).toNormal p v.1 v.2)
      (ball (0 : ℂ) (d N).η_5b ×ˢ ball (0 : MPt) (d N).ρ₀) := fun v hv =>
    (hDev0.2.2.2.2.2.2.2.2.1 ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
      (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (hε_in v)
  have hF_an_p : ∀ a' b' : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => (d N).F_hit ((p, v.1), v.2) a' b')
      (ball (0 : ℂ) (d N).η_5b ×ˢ ball (0 : Point) (d N).R_hit) := fun a' b' v hv =>
    (hHF0.2.2.2.2.2.1 a' b' ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
      (f := fun w : ℂ × Point => ((p, w.1), w.2)) (hε_in v)
  have hγ_an_p : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => (d N).γ_hit ((p, v.1), v.2))
      (ball (0 : ℂ) (d N).η_5b ×ˢ flowDom (d N).R_hit 5 (d N).T_hit) := fun v hv =>
    (hHF0.2.2.2.2.2.2.1 ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
      (f := fun w : ℂ × (Point × Point × ℂ) => ((p, w.1), w.2)) (hε_in v)
  have hA_an_p : ∀ l m' : Fin 6, AnalyticOnNhd ℂ
      (fun v : ℂ × (Point × Point × ℂ) => (d N).A_tr ((p, v.1), v.2) l m')
      (ball (0 : ℂ) (d N).η_5b ×ˢ flowDom (d N).R_hit 5 (d N).T_hit) := fun l m' v hv =>
    (hHF0.2.2.2.2.2.2.2.1 l m' ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
      (f := fun w : ℂ × (Point × Point × ℂ) => ((p, w.1), w.2)) (hε_in v)
  have hBig_p : ∀ i, ∀ w ∈ k5Tube (d N).δ_big (d N).R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => (E.readout N p).lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      (E.readout N p).lift.rayPoint 0 i w 0 = ft2RayBase i w ∧
      ‖ft2RayBase i w‖ < (d N).R_hit ∧
      (∀ t ∈ ball (0 : ℂ) (d N).ρ_ray, (E.readout N p).lift.rayPoint 0 i w t = ft2RayPoint i w t) ∧
      ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
        (E.readout N p).lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, 0) := by
    intro i w hw
    have hwc : w ∈ k5Tube (d N).δ_c (d N).R_c := fsc_k5Tube_mono hδbig_c hRbig_c hw
    have hc := hCan'.1 i w hwc
    have h0c : (0 : ℂ) ∈ ball (0 : ℂ) (d N).ρ₀_c := mem_ball_self (hρray_pos.trans hρray_c)
    rw [hR_eq]
    refine ⟨(hc.2 0 h0c).1, ?_, fsc_ft2RayBase_norm_lt hδbig_pos hRbig_2.le i hw |>.trans h3δbig,
      fun t ht => (hc.2 t (ball_subset_ball hρray_c.le ht)).2.1, (hc.2 0 h0c).2.2.1⟩
    rw [(hc.2 0 h0c).2.1]; unfold ft2RayPoint; simp
  have hSm_ray : ∀ i, ∀ w ∈ k5Tube (δ_mon N) (R_mon N),
      ball (0 : ℂ) (d N).ρ_ray ⊆ (E.readout N p).rayDomain i w ∧
      ‖ft2RayBase i w‖ + (2 * (d N).ρ_ray) * ‖ft2RayDir i w‖ < (d N).R_hit ∧
      ∀ t ∈ ball (0 : ℂ) (d N).ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
          (E.readout N p).lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
        (E.readout N p).lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
        (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
          (E.readout N p).lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
        jetTrunc N (fun ε =>
          metricPair ((E.readout N p).lift.auxMetric ε
              ((E.readout N p).lift.rayPoint ε i w t))
            (deriv ((E.readout N p).lift.rayPoint ε i w) t)
            (deriv ((E.readout N p).lift.rayPoint ε i w) t)) = 0 ∧
        ∀ m' : Index, jetTrunc N (fun ε =>
          deriv (fun s => deriv ((E.readout N p).lift.rayPoint ε i w) s m') t +
            christoffelAction ((E.readout N p).lift.auxMetric ε)
              ((E.readout N p).lift.rayPoint ε i w t)
              (deriv ((E.readout N p).lift.rayPoint ε i w) t)
              (deriv ((E.readout N p).lift.rayPoint ε i w) t) m') = 0 := by
    intro i w hw
    have hwc : w ∈ k5Tube (d N).δ_c (d N).R_c :=
      fsc_k5Tube_mono (hδsm_big.le.trans hδbig_c) (hRsm_big.le.trans hRbig_c) hw
    have hc := hCan'.1 i w hwc
    rw [hR_eq]
    refine ⟨(ball_subset_ball hρray_c.le).trans hc.1, ?_,
      fun t ht => hc.2 t (ball_subset_ball hρray_c.le ht)⟩
    have hb := fsc_ft2RayBase_norm_lt hδsm_pos hRsm_2.le i hw
    have hd' := fsc_ft2RayDir_norm_lt hRsm_2 i hw
    have hprod : (2 * (d N).ρ_ray) * ‖ft2RayDir i w‖ ≤ (2 * (d N).ρ_ray) * 4 :=
      mul_le_mul_of_nonneg_left hd'.le (by linarith)
    linarith
  have hOv_hit : ∀ i j, ∀ z ∈ (E.stage N p).overlap i j,
      (E.readout N p).lift.hitTime 0 i j z = ft2HitTime i j z ∧
      ‖ft2HitTime i j z‖ < min (d N).ρ_ray ((d N).T_hit / 4) := by
    intro i j z hz
    have hz0 : z ∈ (E₀.stage N p).overlap i j := hOv0 N p i j hz
    have hzS : z ∈ supplementTubeOverlap (δ_mon N) (R_mon N) i j := hOvSub N p i j hz
    rw [hR_eq]
    exact ⟨hCan'.2 i j z hz0,
      (fsc_ft2HitTime_norm_lt hδsm_pos hRsm_2.le i j hzS).trans (by linarith [h3δt_min])⟩
  obtain ⟨physicalHitTime, chartToPhysical, chartToSource, projectedVelocityScale, affineSlope, affineOrigin,
    hFields, hOvPhys, hSingle⟩ :=
    srcHit N (a.label p) P (E.stage N p) (E.readout N p)
      (d N).η_5b (d N).ρ₀ (d N).R_hit (d N).T_hit (d N).δ_big (d N).R_big (δ_mon N) (R_mon N)
      (d N).rPt_c (d N).ρ_ray
      ((d N).g_off p) ((d N).toNormal p)
      (fun ε x => (d N).F_hit ((p, ε), x)) (fun ε x v t => (d N).γ_hit ((p, ε), x, v, t))
      hP.1 hC_stage hR_read hAn hSel hMulV2
      hη_5b hR_hit h3RT hRρ hrPt_pos (by rw [hR_eq]; exact hRad'.1) hρ₀_rPt hρray_pos hρray_T
      hδsm_pos hδsm_big hRsm_gt1 hRsm_big hRbig_2 (by rw [hR_eq]; exact hRsm_Rd.le.trans hRad'.2.1)
      (hChartSub N p) (hOvSub N p) hBig_p
      (fun i z hz => let h := hSm_ray i z (hChartSub N p i hz)
        ⟨h.1, h.2.1, fun t ht => let ht' := h.2.2 t ht; ⟨ht'.2.2.2.1, ht'.2.2.2.2⟩⟩)
      hOv_hit (fun x hx => by rw [hR_eq]; exact hDens0' x hx)
      hg_an_p htn_an_p hF_an_p hγ_an_p
      (fun x hx => ⟨(hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).1, (hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).2.2⟩)
      (hHF0.2.2.2.2.2.2.2.2.2.1 p hp) (hHF0.2.2.2.2.2.2.2.2.2.2.1 p hp)
      (fun ε hε =>
        let hr' := hDev0.2.2.2.2.2.2.2.2.2.2.1 p hp ε hε
        let hh' := hHF0.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hp, hε⟩
        ⟨hr'.1, fun x hx a' b' => by rw [hR_eq]; exact (hr'.2.2.2.2 x hx a' b').2, hh'.1, hh'.2.2⟩)
  obtain ⟨bundleToPhysical, hPhysTrans⟩ :=
    physTrans N (a.label p) P (E.stage N p) (d N).D (E.readout N p)
      (d N).η_5b (d N).ρ₀ (d N).R_hit (d N).T_hit (d N).ρg (d N).Kg (d N).Tg
      (d N).δ_big (d N).R_big (δ_mon N) (R_mon N) (d N).rPt_c (d N).ρ_ray
      ((d N).g_off p) ((d N).fromNormal p) ((d N).toNormal p) ((d N).rawGeodesic p)
      (fun ε x => (d N).F_hit ((p, ε), x)) (fun ε x v t => (d N).γ_hit ((p, ε), x, v, t))
      (fun ε x v t => (d N).A_tr ((p, ε), x, v, t))
      physicalHitTime chartToPhysical chartToSource projectedVelocityScale affineSlope affineOrigin
      hP.1 hC_stage hR_read hAn hMulV2 hSelV2 hAffV2
      hη_5b hR_hit h3RT hRρ hDev0.2.2.2.1 hr_Kg hDev0.2.2.2.2.2.1 hr_ρ₀
      hrPt_pos (by rw [hR_eq]; exact hRad'.1) hρ₀_rPt hρray_pos hρray_T
      hδsm_pos hδsm_big hRsm_gt1 hRsm_big hRbig_2 (hChartSub N p) (hOvSub N p)
      (fun i w hw => let h := hBig_p i w hw; ⟨h.1, h.2.1, h.2.2.1⟩)
      (fun i z hz => let h := hSm_ray i z (hChartSub N p i hz); ⟨h.1, h.2.1⟩)
      hOv_hit (fun x hx => by rw [hR_eq]; exact hDens0' x hx)
      hg_an_p htn_an_p hF_an_p hγ_an_p hA_an_p
      (fun x hx => ⟨(hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).1, (hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).2.2⟩)
      (hHF0.2.2.2.2.2.2.2.2.2.1 p hp) (hHF0.2.2.2.2.2.2.2.2.2.2.1 p hp)
      (fun ε hε =>
        let hr' := hDev0.2.2.2.2.2.2.2.2.2.2.1 p hp ε hε
        let hh' := hHF0.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hp, hε⟩
        ⟨hr'.1, fun x hx a' b' => by rw [hR_eq]; exact (hr'.2.2.2.2 x hx a' b').2,
          hh'.1, hh'.2.1, hh'.2.2⟩)
      (by rw [hR_eq]; exact hDev_p.2.1)
      (fun x hx q => hDev_p.2.2.1 x (ball_subset_ball (le_min hr_ρ₀ hr_Kg) hx) q)
      hDev_p.2.2.2.1 hDev_p.2.2.2.2.1 hFields hOvPhys hSingle
  let L : FiniteSourceMetricLift :=
    { toRawSourceOpticalLift := (E.readout N p).lift
      metric := (d N).g_off p
      rawGeodesic := (d N).rawGeodesic p
      fromNormal := (d N).fromNormal p
      toNormal := (d N).toNormal p
      chartToPhysical := chartToPhysical
      chartToSource := chartToSource
      bundleToPhysical := bundleToPhysical
      affineOrigin := affineOrigin
      affineSlope := affineSlope
      projectedVelocityScale := projectedVelocityScale
      physicalHitTime := physicalHitTime }
  let A : FinitePhysicalRayFlow :=
    { ambientRadius := (d N).ρ₀
      chartRadius := (d N).R_hit
      velocityBound := 5
      timeRadius := (d N).T_hit
      frame := fun ε x => (d N).F_hit ((p, ε), x)
      geodesic := fun ε x v t => (d N).γ_hit ((p, ε), x, v, t)
      parallelTractor := fun ε x v t => (d N).A_tr ((p, ε), x, v, t) }
  have hRehit : IsFiniteRehitOpticalComparison (E.stage N p) L ((d N).Y P p) ((d N).normalized P p) :=
    rehitComp P hP.1 N (a.label p) (E.stage N p) (E.readout N p)
      (d N).η_5b (d N).ρ₀ (d N).R_hit (d N).T_hit (d N).δ (d N).Rd (d N).r (d N).rg (d N).aff
      (d N).δ₁ (d N).R₁ (d N).η_ov (d N).m (d N).ρ (d N).ρX (d N).ρ_jac (d N).r_ode (d N).ρE
      (δ_mon N) (R_mon N) (d N).rPt_c (d N).ρ_ray
      ((d N).g_off p) ((d N).toNormal p)
      (fun v => (d N).F_hit ((p, v.1), v.2)) (fun v => (d N).γ_hit ((p, v.1), v.2))
      (fun v => (d N).I ((p, v.1), v.2)) (fun v => (d N).E4 ((p, v.1), v.2))
      (fun v => (d N).dens ((p, v.1), v.2)) (fun i v => (d N).M i ((p, v.1), v.2))
      (fun i v => (d N).Y_j i (((p, v.1.1), v.1.2), v.2))
      (fun i v => (d N).Z_j i (((p, v.1.1), v.1.2), v.2))
      (fun i v => (d N).F_0 i (((p, v.1.1), v.1.2), v.2))
      ((d N).Y_base p) L A
      hC_stage hR_read hAn hRawOpt hMulV2 hSel hAff
      hη_5b hR_hit h3RT hRρ hδ hRd1 hr hrE haff hm hδ₁ hR₁1 hR₁65 hη0 hη1
      hρE hρ_jac hρ_jacT hr_ode hr_ode2 hρ_eq hρX_eq hρX_jac h300
      hδ₁R h18R h40R h600T h5076T h5084E hcanonR hcanonδ
      hrPt_pos (by rw [hR_eq]; exact hRad'.1) hρ₀_rPt hρray_pos hρray_min
      hδsm_pos hδsm_min hRsm_gt1 hRsm_Rd hRsm_R1 (by rw [hR_eq]; exact hRsm_Rd.le.trans hRad'.2.1)
      (hChartSub N p) (hOvSub N p)
      hg_an_p htn_an_p
      (fun x hx => ⟨(hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).1,
        (hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).2.2, by rw [hR_eq]; exact hDens0' x hx⟩)
      hDev_p.2.2.2.2.2.1 (hHF0.2.2.2.2.2.2.2.2.2.1 p hp) (hHF0.2.2.2.2.2.2.2.2.2.2.1 p hp)
      hF_an_p hγ_an_p
      (fun ε hε =>
        let hr' := hDev0.2.2.2.2.2.2.2.2.2.2.1 p hp ε hε
        let hh' := hHF0.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hp, hε⟩
        ⟨hr'.1, fun x hx a' b' => by rw [hR_eq]; exact (hr'.2.2.2.2 x hx a' b').2, hh'.1, hh'.2.2⟩)
      (fun v hv => (hE4A ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (hε_in v))
      (fun v hv => (hdensA ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (hε_in v))
      (fun ε hε => hE4inv p hp ε hε)
      (hMoserFlat p hp)
      (fun i a' b' v hv => (hMjac_an i a' b' (((p, v.1.1), v.1.2), v.2) ⟨⟨⟨hp, hv.1.1⟩, hv.1.2⟩, hv.2⟩).comp
        (f := fun w : (ℂ × P9Pt) × ℂ => (((p, w.1.1), w.1.2), w.2)) (hε_in2 v))
      (fun i a' b' v hv => (hF0_an i a' b' (((p, v.1.1), v.1.2), v.2) ⟨⟨⟨hp, hv.1.1⟩, hv.1.2⟩, hv.2⟩).comp
        (f := fun w : (ℂ × P9Pt) × ℂ => (((p, w.1.1), w.1.2), w.2)) (hε_in2 v))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hPhysTrans (hSliceAn p hp)
      (fun i q hq => hPhysAll i ((p, q.1), q.2) ⟨⟨hp, hq.1⟩, hq.2⟩)
      (fun ε hε => hThk p hp ε hε)
      (fun ε hε => hEvEq p hp ε hε)
      (fun ε hε => hOv p hp ε hε)
      (fun ε hε => hPtAll p hp ε hε)
      (fun i w hw =>
        let hr' := hSm_ray i w hw
        let hf' := hFields i w hw
        ⟨hr'.1, hr'.2.1, fun t ht => let ht' := hr'.2.2 t ht; ⟨ht'.1, ht'.2.1, ht'.2.2.1⟩,
          hf'.1, hf'.2.1, hf'.2.2.2.1, hf'.2.2.2.2.1,
          hf'.2.2.2.2.2.1, hf'.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.2⟩)
      (fun i j z hz =>
        let ho' := hOv_hit i j z hz
        let hzS := hOvSub N p i j hz
        ⟨ho'.1, ho'.2,
          fsc_supplementOverlap_subset_launchOverlapCore
            (hδsm_min.le.trans (min_le_left _ _)) hRsm_Rd.le hη0 hRsm_ηinv i j hzS,
          hzS.2.2⟩)
      (fun i z hz =>
        let hr' := hSm_ray i z (hChartSub N p i hz)
        let hs' := hSingle i z hz
        ⟨hr'.1,
          (fsc_ft2RayBase_norm_lt hδsm_pos hRsm_2.le i (hChartSub N p i hz)).trans (by linarith [h3δt_r4]),
          fun t ht => let ht' := hr'.2.2 t ht; let hst := hs'.2.2.2.2.2.2.2.2.2.2 t ht
            ⟨ht'.2.1, hst.1, hst.2.1, hst.2.2⟩⟩)
  -- Flat `ε = 0` evaluation identity `storedEval ((d N).Y P p 0) true x = x` near `0`
  have hEvalFlat0 : ∀ᶠ x in 𝓝 (0 : MPt), storedEval ((d N).Y P p 0) true x = x := by
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (d N).η_5b := mem_ball_self hη_5b
    have hPt0 := hPtAll p hp 0 h0b
    have hM0_inv : ∀ z ∈ k5Tube (d N).δ (d N).Rd,
        storedMoser ((d N).Y P p 0) (false, false) true (generationFlatToPhysical z) = z := by
      intro z hz
      obtain ⟨_, _, hM⟩ := hPt0.2.2.2.1
      have h1 := (hM (false, false) z hz).2.2.1
      have h2 := (hThk p hp 0 h0b (false, false) z (self_subset_thickening hm _ hz)).1
      have h3 := hMoserFlat p hp (false, false) z hz
      change storedMoser ((d N).Y_base p 0) (false, false) true (generationFlatToPhysical z) = z
      rw [← h3, ← h2]
      exact h1
    have hAn_w : ∀ s : Fin 2, AnalyticOnNhd ℂ
        (fun v : MPt × K5Dir => (d N).Y P p 0 (.graphDirectionInverse (false, false) s) v)
        (ball (0 : MPt) (d N).r ×ˢ ball (0 : K5Dir) (d N).Rd) := by
      intro s v hv
      obtain ⟨_, _, _, _, _, _, _, hCorePt, _, _, hBufS⟩ := hBuf
      have hcore : v ∈ (d N).D.parent (.graphDirectionInverse (false, false) s) :=
        (hBufS (.graphDirectionInverse (false, false) s)).2.2.1
          (((hCorePt v.1 hv.1).2.2 (false, false) v.2 (mem_ball_zero_iff.mp hv.2)).2.2 s)
      have hcomp := hSliceAn p hp (.graphDirectionInverse (false, false) s)
        ((0 : GenerationParam 0), (0 : ℂ), v)
        ⟨Set.mem_univ _, Metric.mem_closedBall_self le_rfl, hcore⟩
      exact hcomp.comp_of_eq (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
    have hE4_cont : ContinuousAt (fun y => (d N).E4 ((p, 0), y)) 0 :=
      ((hE4A ((p, 0), 0) ⟨⟨hp, h0b⟩, mem_ball_self hρE⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).continuousAt
    exact fsc_flat_eval_id hP.1 hδ hRd1 hr hrE hR_hit h3RT hρE
      (hHF0.2.2.2.2.2.2.2.2.2.1 p hp) (hHF0.2.2.2.2.2.2.2.2.2.2.1 p hp)
      (hHF0.2.2.2.2.2.2.2.2.2.2.2 (p, 0) ⟨hp, h0b⟩).2.2
      ⟨rfl, rfl, rfl, rfl⟩ hM0_inv hPt0.2.2.2.2.1 hPt0.2.2.2.2.2.2.2.2.2.2.2.1
      (fun x => ⟨(hEvEq p hp 0 h0b x).1, (hEvEq p hp 0 h0b x).2.1⟩)
      (fun y hy => let h := hE4inv p hp 0 h0b y hy; ⟨h.1, h.2.1, h.2.2.1⟩)
      hE4_cont hAn_w
  have hEv_p : ∀ᶠ ε in 𝓝 (0 : ℂ),
      let physical := generationPhysicalRay P (a.label p) L A
      IsPrescribedMoser P (generationRayForms (physical ε)) (F.domain N p) ((d N).Y P p ε) ∧
      IsLaunchChartNormalization P (F.domain N p) ((d N).Y P p ε) (physical ε) ((d N).normalized P p ε) ∧
      IsPrescribedAuxiliaryMetric (F.domain N p) ((d N).Y P p ε) (L.metric ε) ∧
      IsStoredRayGeometry (F.domain N p) ((d N).Y P p ε) ((d N).normalized P p ε) ∧
      IsLaunchFreshStoredOptics P (F.domain N p) ((d N).Y P p ε) ((d N).normalized P p ε) (L.metric ε) ∧
      IsActualCentralStorage (F.domain N p) ((d N).Y P p ε) ((d N).normalized P p ε) ∧
      IsPushedForwardSkies (F.domain N p) ((d N).Y P p ε) (physical ε) ((d N).normalized P p ε) ∧
      IsConjugateNormalizedOverlaps (F.domain N p) ((d N).Y P p ε) (physical ε) ((d N).normalized P p ε) ∧
      CentralDirectionStorage ((d N).Y P p ε) ∧
      CentralHitTimeStorage (F.domain N p) ((d N).Y P p ε) := by
    rw [hFdom N p]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_5b)] with ε hε
    obtain ⟨_, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hPtAll p hp ε hε
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hWit : IsFiniteSixComponentProlongationWitness P a E F N p L A
      (fun ε => normalizedTractorCompletion ((d N).Y P p ε)
        (generationPhysicalRay P (a.label p) L A ε) ((d N).normalized P p ε))
      ((d N).Y P p) :=
    fsc_prolongation_witness hProp54 jetCalc hJointMet hGermTaylor hCoeffRec hUniq
      hRing hRem hCoeffTrunc hP.1
      (by rw [hFdom N p]; exact hBuf)
      (by rw [hFMdef N p]; exact hDev_p.1) rfl
      (by rw [hFdom N p, hR_eq]; exact hRad'.2.2)
      (by rw [hFdom N p, hR_eq]; exact hRad'.2.1)
      (by rw [hFdom N p]; exact hPhysTrans)
      hRehit (hFinSec p hp)
      (by rw [hFdom N p]; exact (hPtAll p hp 0 (mem_ball_self hη_5b)).2.2.2.2.2.2.2.2.1)
      (by rw [hFdom N p]; exact hSliceAn p hp)
      hEv_p
      (by rw [hFMdef N p]; exact hDev_p.2.2.2.2.2.2)
      (fun s x _ => hFXdef N p s x) hEvalFlat0
  have hPushC : IsFiniteRehitCauchyPushforward (E.stage N p) L ((d N).Y P p)
      (fun ε => normalizedTractorCompletion ((d N).Y P p ε)
        (generationPhysicalRay P (a.label p) L A ε) ((d N).normalized P p ε)) :=
    fsc_rehit_cauchy_pushforward chartComp ovFactors jetCalc P hP.1 N (a.label p)
      (E.stage N p) (E.readout N p)
      (d N).η_5b (d N).ρ₀ (d N).R_hit (d N).T_hit (d N).δ (d N).Rd (d N).r (d N).rg (d N).aff
      (d N).δ₁ (d N).R₁ (d N).η_ov (d N).m (d N).ρ (d N).ρX (d N).ρ_jac (d N).ρE
      (δ_mon N) (R_mon N) (d N).rPt_c (d N).ρ_ray
      ((d N).g_off p) ((d N).toNormal p)
      (fun v => (d N).F_hit ((p, v.1), v.2)) (fun v => (d N).γ_hit ((p, v.1), v.2))
      (fun v => (d N).I ((p, v.1), v.2)) (fun v => (d N).E4 ((p, v.1), v.2))
      (fun v => (d N).dens ((p, v.1), v.2)) (fun i v => (d N).M i ((p, v.1), v.2))
      (fun i v => (d N).F_0 i (((p, v.1.1), v.1.2), v.2))
      ((d N).Y_base p) L A
      hC_stage hR_read hSel hη_5b hR_hit h3RT hRρ hδ hRd1 hr hrE hm hδ₁ hR₁65 hρE hρ_jacT
      hρX_eq hρX_jac hδ₁R h18R h600T h5076T h5084E hcanonδ
      hρ₀_rPt (by rw [hR_eq]; exact hRad'.1) hρray_pos hρray_min hδsm_min hRsm_Rd (hChartSub N p)
      hg_an_p htn_an_p
      (fun x hx => ⟨(hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).1,
        (hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).2.2, by rw [hR_eq]; exact hDens0' x hx⟩)
      (hHF0.2.2.2.2.2.2.2.2.2.1 p hp) (hHF0.2.2.2.2.2.2.2.2.2.2.1 p hp)
      hF_an_p hγ_an_p
      (fun ε hε =>
        let hh' := hHF0.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hp, hε⟩
        ⟨hh'.1, hh'.2.2⟩)
      (fun v hv => (hE4A ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (hε_in v))
      (fun v hv => (hdensA ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (hε_in v))
      (fun ε hε => hE4inv p hp ε hε)
      (hMoserFlat p hp)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hSliceAn p hp)
      (fun l q hq t ht => let hp' := (hPhysAll l ((p, q.1), q.2) ⟨⟨hp, hq.1⟩, hq.2⟩).1 t ht
        ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, hp'.2.2.2.2.1⟩)
      (fun ε hε => hThk p hp ε hε)
      (fun ε hε => hEvEq p hp ε hε)
      (fun ε hε => let hpt := hPtAll p hp ε hε; ⟨hpt.2.2.2.1, hpt.2.2.2.2.2.2.2.2.2.1⟩)
      (fun l w hw =>
        let hr' := hSm_ray l w hw
        let hf' := hFields l w hw
        ⟨hr'.1, hr'.2.1, fun t ht => let ht' := hr'.2.2 t ht; ⟨ht'.1, ht'.2.1, ht'.2.2.1⟩,
          hf'.1, hf'.2.1, hf'.2.2.2.1, hf'.2.2.2.2.2.1, hf'.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.1⟩)
      (fun l z hz =>
        let hr' := hSm_ray l z (hChartSub N p l hz)
        let hs' := hSingle l z hz
        ⟨hr'.1,
          (fsc_ft2RayBase_norm_lt hδsm_pos hRsm_2.le l (hChartSub N p l hz)).trans (by linarith [h3δt_r4]),
          fun t ht => let ht' := hr'.2.2 t ht; let hst := hs'.2.2.2.2.2.2.2.2.2.2 t ht
            ⟨ht'.2.1, hst.1, hst.2.1, hst.2.2⟩⟩)
  refine ⟨by rw [hFdom N p]; exact hBuf, by rw [hFMdef N p]; exact hDev_p.1,
    L, A, _, (d N).Y P p, hWit, hPushC, ?_⟩
  intro i z hz
  let x := ft2RayBase i z
  have hSmall := hChartSub N p i hz
  have hModelSub : k5Tube (δ_mon N) (R_mon N) ⊆ k5Tube (d N).δ (d N).Rd :=
    fsc_k5Tube_mono (hδsm_min.le.trans (min_le_left _ _)) hRsm_Rd.le
  have hzModel : z ∈ (F.domain N p).chart i := by
    rw [hFdom N p]
    exact hModelSub hSmall
  have hPt : x ∈ ball (0 : MPt) (F.domain N p).pointRadius := by
    rw [hFdom N p]
    change x ∈ ball (0 : MPt) (d N).r
    rw [mem_ball_zero_iff]
    exact (fsc_ft2RayBase_norm_lt hδsm_pos hRsm_2.le i hSmall).trans (by linarith [h3δt_r4])
  have hBig := hBig_p i z (fsc_k5Tube_mono hδsm_big.le hRsm_big.le hSmall)
  have hHit : x ∈ ball (0 : MPt) (d N).R_hit := mem_ball_zero_iff.mpr hBig.2.2.1
  have hNormal : x ∈ ball (0 : MPt) (d N).ρ₀ := ball_subset_ball hRρ.le hHit
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (d N).η_5b := mem_ball_self hη_5b
  have hf := hFields i z hSmall
  have hFlat : L.chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser ((d N).Y P p 0) i false := by
    filter_upwards [(fsc_isOpen_k5Tube (δ_mon N) (R_mon N)).mem_nhds hSmall] with w hw
    have hmModel := hModelSub hw
    have hM := (hThk p hp 0 h0 i w (self_subset_thickening hm _ hmModel)).1
    change chartToPhysical 0 i w = storedMoser ((d N).Y_base p 0) i false w
    rw [hM, hMoserFlat p hp i w hmModel]
    exact (hFields i w hw).2.2.2.2.2.2.1
  exact ⟨hzModel, hPt, hBig.2.1,
    hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
    hf.1, analyticAt_pi_iff.mpr hf.2.1, hf.2.2.2.1, hf.2.2.1,
    htn_an_p (0, x) ⟨h0, hNormal⟩, (hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hNormal).2.2,
    fun b c => ⟨hg_an_p b c (0, x) ⟨h0, hNormal⟩, hF_an_p b c (0, x) ⟨h0, hHit⟩⟩, hFlat⟩

private theorem fsc_part1
    (hProp54 : T_5_4_normal_tractor_prolongation_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (hJointMet : T_6_3_launch_joint_finite_metric_from_storage)
    (hGermTaylor : T_6_3_amplitude_metric_entry_germ_eq_of_taylor)
    (hCoeffRec : T_a_3_coeff_records_complex)
    (hUniq : T_a_4_formal_marked_normal_uniqueness)
    (hRing : T_6_jet_trunc_ring_hom)
    (hRem : T_6_jet_trunc_of_remainder)
    (hCoeffTrunc : T_6_jet_coeff_trunc_formula)
    (physTrans : T_5_9_finite_physical_transport_v1)
    (rehitComp : T_5_9_rehit_optical_comparison_v1)
    (chartComp : T_5_9_rehit_chart_comparison_v1)
    (ovFactors : T_5_9_rehit_overlap_factors_v1)
    (srcHit : T_5_9_source_to_physical_hit_v1)
    (tubeShrink : T_5_9_stage_tube_shrink_v1)
    (finSec : T_5_9_offshell_finite_section_v1)
    (hitFlow : T_5_9_offshell_hit_flow_v1)
    (moserFlow : T_5_9_offshell_moser_flow_v1)
    (normalDev : T_5_9_offshell_normal_dev_v1)
    (opticsGeom : T_5_9_offshell_optics_geom_v1) :
    ∀ (P : GenerationPresentation), IsP59RepairPresentation P →
      ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      ∀ (E₀ : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
        HasCanonicalReadoutTranscriptOn P a U E₀ →
        ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
          HasFamilyUniformSec5TranscriptOn P a F.nearby E ∧
          HasSec5TranscriptSupplementCore P a E ∧
          IsFullFiniteSourceNormalizationV2 P a E F ∧
          (∀ N p, p ∈ F.nearby →
            ∃ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
              (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
              IsFiniteSixComponentProlongationWitness P a E F N p L A normalized' Y ∧
              IsFiniteRehitCauchyPushforward (E.stage N p) L Y normalized' ∧
              (∀ i, ∀ z ∈ (E.stage N p).chart i,
                let x := ft2RayBase i z
                z ∈ (F.domain N p).chart i ∧
                x ∈ ball (0 : MPt) (F.domain N p).pointRadius ∧
                (E.readout N p).lift.rayPoint 0 i z 0 = x ∧
                L.physicalHitTime 0 i z = 0 ∧
                L.chartToPhysical 0 i z = generationFlatToPhysical z ∧
                L.affineSlope 0 i z = generationHilbertFrameSign i ∧
                AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) ∧
                AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2) (0, z) ∧
                AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, z) ∧
                AnalyticAt ℂ (fun v : ℂ × P9Pt => L.projectedVelocityScale v.1 i v.2) (0, z) ∧
                AnalyticAt ℂ (fun v : ℂ × MPt => L.toNormal v.1 v.2) (0, x) ∧
                L.toNormal 0 x = x ∧
                (∀ b c : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L.metric v.1 v.2 b c) (0, x) ∧
                  AnalyticAt ℂ (fun v : ℂ × MPt => A.frame v.1 v.2 b c) (0, x)) ∧
                L.chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser (Y 0) i false)) ∧
          ∃ (δ R : ℕ → ℝ),
            (∀ N, 0 < δ N ∧ 1 < R N ∧ δ (N + 1) ≤ δ N ∧ R (N + 1) ≤ R N) ∧
            E = p59ShrinkTranscriptTubes E₀ δ R ∧
            F.nearby ⊆ U := by
  intro P hP k a ha E₀ U hCanRec
  obtain ⟨hUo, hretU, hclU, _hKU, hFamV2₀, hSupp₀, hStageEx⟩ := hCanRec
  obtain ⟨U₀, hU₀o, hretU₀, hclU₀U, hKU₀⟩ := fsc_between_open ha.2.1 hUo hretU
  have hU₀U : U₀ ⊆ U := subset_closure.trans hclU₀U
  have hclU₀base : closure U₀ ⊆ a.base := hclU₀U.trans (subset_closure.trans hclU)
  have hU₀base : U₀ ⊆ a.base := subset_closure.trans hclU₀base
  have hex : ∀ N : ℕ, ∃ d : FscStageData k N, FscStageProp P a E₀ U U₀ d := fun N =>
    fsc_build_stage finSec hitFlow moserFlow normalDev opticsGeom
      hP ha hclU hFamV2₀ hU₀o hretU₀ hclU₀U hKU₀ N (hStageEx N)
  choose d hd using hex
  let δ_mon : ℕ → ℝ := fsc_monSeq (fun N => (d N).δ_target)
  let R_mon : ℕ → ℝ := fsc_monSeq (fun N => (d N).R_target)
  have hmon : ∀ N, 0 < δ_mon N ∧ 1 < R_mon N ∧ δ_mon (N + 1) ≤ δ_mon N ∧ R_mon (N + 1) ≤ R_mon N :=
    fun N => ⟨fsc_monSeq_gt (fun n => (hd n).1) N, fsc_monSeq_gt (fun n => (hd n).2.1) N,
      fsc_monSeq_anti _ N, fsc_monSeq_anti _ N⟩
  obtain ⟨hFamV2, hSupp, hReadEq, hChartSub, hOvSub⟩ :=
    tubeShrink P a E₀ δ_mon R_mon hFamV2₀ hSupp₀ hmon
  let E : Sec5ExecutionTranscript k := p59ShrinkTranscriptTubes E₀ δ_mon R_mon
  let F : FiniteGenerationNormalization k :=
    { nearby := U₀
      domain := fun N _ => (d N).D
      jointCore := fun N s => U₀ ×ˢ (d N).D.core s
      X := fun N p s x => jetTrunc N (fun ε => (d N).Y P p ε s x)
      formalMetric := fun N p => (d N).formalMetric p }
  have hFamOn : HasFamilyUniformSec5TranscriptOn P a U₀ E := by
    refine ⟨hFamV2, hU₀o, hretU₀, hclU₀base, hKU₀, fun N => ?_⟩
    obtain ⟨δ_c, R_c, rPt_c, rDir_c, η_c, _, _, hStageN, _⟩ := hStageEx N
    obtain ⟨_, _, hδ_c, hR_c, _, hrPt_c, hrDir_c, hη_c, _, hStageRad, hStageTubes,
      _, _, _, _, _, _, _, _, hRawAn, hDensAn⟩ := hStageN
    refine ⟨rPt_c, rDir_c, min δ_c (δ_mon N), min R_c (R_mon N), η_c,
      hrPt_c, hrDir_c, lt_min hδ_c (hmon N).1, lt_min hR_c (hmon N).2.1, hη_c, ?_, ?_, ?_⟩
    · intro p hp
      refine ⟨(hStageRad p (hU₀U hp)).1, (hStageRad p (hU₀U hp)).2, fun i z hz => ?_⟩
      exact ⟨(hStageTubes p (hU₀U hp)).1 i
        (fsc_k5Tube_mono (min_le_left _ _) (min_le_left _ _) hz),
        fsc_k5Tube_mono (min_le_right _ _) (min_le_right _ _) hz⟩
    · exact fun a₁ b₁ => (hRawAn a₁ b₁).mono (prod_mono hU₀U subset_rfl)
    · exact hDensAn.mono (prod_mono hU₀U subset_rfl)
  have hStageWitness := fsc_part1_stage_witness hProp54 jetCalc hJointMet hGermTaylor hCoeffRec hUniq
    hRing hRem hCoeffTrunc physTrans rehitComp chartComp ovFactors srcHit
    hP hU₀U hU₀base d hd δ_mon R_mon hmon (fun N => fsc_monSeq_le _ N) (fun N => fsc_monSeq_le _ N)
    E F (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    hFamV2 hReadEq hChartSub hOvSub (fun _ _ _ _ _ hz => hz.1)
  refine ⟨E, F, hFamOn, hSupp, ⟨⟨hU₀o, hretU₀, hU₀base⟩, ?_, ?_⟩, ?_,
    ⟨δ_mon, R_mon, hmon, rfl, hU₀U⟩⟩
  · intro N s
    have hSkyN : ∀ s', StoredSkyCore s' ⊆ (d N).D.core s' := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, hSkyCore, _⟩ := hd N
      exact hSkyCore
    refine ⟨hU₀o.prod (fsc_isOpen_an11DomainCore _ _ _ _ _ _ _ _ s),
      prod_mono subset_rfl (hSkyN s), fun _ hz => hz⟩
  · intro N p hp
    obtain ⟨hBuf, hFinMet, L, A, normalized', Y, hWit, _⟩ := hStageWitness N p hp
    exact ⟨hBuf, hFinMet, L, A, normalized', Y,
      hWit.1, hWit.2.1, hWit.2.2.1, hWit.2.2.2.1, hWit.2.2.2.2.1, hWit.2.2.2.2.2.1,
      hWit.2.2.2.2.2.2.1, hWit.2.2.2.2.2.2.2.1, hWit.2.2.2.2.2.2.2.2.1,
      hWit.2.2.2.2.2.2.2.2.2.1, hWit.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro N p hp
    obtain ⟨_, _, L, A, normalized', Y, hWit, hPushC, hRehitAnalytic⟩ := hStageWitness N p hp
    exact ⟨L, A, normalized', Y, hWit, hPushC, hRehitAnalytic⟩

/-! ### Part 7: Main Exported Theorem (`S_6_3_finite_section_rehit_analytic_witness_v1_v1`) -/

/-- Stage 1 proof of Card 2B (`T_6_3_finite_section_rehit_analytic_witness_v1`), strictly without any
Cartan witness `W`. -/
theorem S_6_3_finite_section_rehit_analytic_witness_v1_v1
    (hProp54 : T_5_4_normal_tractor_prolongation_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (hJointMet : T_6_3_launch_joint_finite_metric_from_storage)
    (hGermTaylor : T_6_3_amplitude_metric_entry_germ_eq_of_taylor)
    (hCoeffRec : T_a_3_coeff_records_complex)
    (hUniq : T_a_4_formal_marked_normal_uniqueness)
    (hRing : T_6_jet_trunc_ring_hom)
    (hRem : T_6_jet_trunc_of_remainder)
    (hCoeffTrunc : T_6_jet_coeff_trunc_formula)
    (physTrans : T_5_9_finite_physical_transport_v1)
    (rehitComp : T_5_9_rehit_optical_comparison_v1)
    (chartComp : T_5_9_rehit_chart_comparison_v1)
    (ovFactors : T_5_9_rehit_overlap_factors_v1)
    (srcHit : T_5_9_source_to_physical_hit_v1)
    (tubeShrink : T_5_9_stage_tube_shrink_v1)
    (finSec : T_5_9_offshell_finite_section_v1)
    (hitFlow : T_5_9_offshell_hit_flow_v1)
    (moserFlow : T_5_9_offshell_moser_flow_v1)
    (normalDev : T_5_9_offshell_normal_dev_v1)
    (opticsGeom : T_5_9_offshell_optics_geom_v1) :
    T_6_3_finite_section_rehit_analytic_witness_v1 :=
  fsc_part1 hProp54 jetCalc hJointMet hGermTaylor hCoeffRec hUniq hRing hRem hCoeffTrunc
    physTrans rehitComp chartComp ovFactors srcHit tubeShrink finSec hitFlow moserFlow normalDev opticsGeom

end ProjectiveTwistorEinsteinGerms.Cards

end
