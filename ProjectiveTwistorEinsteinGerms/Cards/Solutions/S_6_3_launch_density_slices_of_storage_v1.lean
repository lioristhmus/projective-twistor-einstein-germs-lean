module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_density_slices_of_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_cartan_metric_frame_jets_on_common_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_density_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_matrix_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_metric_coefficient_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- Group 4 of the slice hypothesis of Theorem 6.3, on the successor normalizations, from
the pre-evaluation graph germs only (besides registered cards and the TC interface). -/
private theorem launchDensitySlicesOfStorage (finiteCartanMetricFrameJets_on_commonBox : T_6_3_metric_coefficient_comparison → T_4_1_family_radial_frame → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_trunc_ring_hom → T_6_jet_coeff_clm_comp → T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_holo_series_fderiv → T_6_3_finite_cartan_metric_frame_jets_on_common_box) (launchDensitySlices : (open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric in open ProjectiveTwistorEinsteinGerms.ActualNonlinearMetricPullback in open scoped Topology in (T_6_jet_multivariate_comp_vec) → (T_6_jet_trunc_residue) → (T_6_jet_trunc_ring_hom) → (T_6_jet_trunc_matrix_inv) → (T_6_amp_coeff_spatial_deriv) → (T_6_jet_coeff_trunc_formula) → (T_6_jet_trunc_inv) → ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {W : CartanGenerationWitness k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {B : AnalyticGenerationNormalization k}, (IsGenerationPresentation P) → (T_6_3_launch_joint_finite_metric_from_storage) → (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → (∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graphBeforeEvaluation i) →
      F.X N p (.graphBeforeEvaluation i) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.graphBeforeEvaluation i) y)) → (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
      IsLaunchFiniteMetricTransport N P (a.label p) (F.domain N p) L A →
      (∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
        MvPowerSeries.coeff d (F.formalMetric N p i j) =
          jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) →
      (∀ i j, AnalyticAt ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j) (0, 0)) →
      ∃ r : ℝ, 0 < r ∧
        (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j) (ball 0 r ×ˢ ball 0 r) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => W.metric p u.1 u.2 i j) (ball 0 r ×ˢ ball 0 r)) ∧
        ∀ x ∈ ball (0 : PlaneWaves.Point) r, ∀ i j,
          jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j)) → ∀ (inv' : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv') →
      F.X N p (.density inv') =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv') y))) (comp : T_6_jet_multivariate_comp_vec)
    (res : T_6_jet_trunc_residue) (ring : T_6_jet_trunc_ring_hom)
    (matInv : T_6_jet_trunc_matrix_inv) (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) (inv : T_6_jet_trunc_inv)
    (formal : T_6_3_metric_coefficient_comparison) (familyFrame : T_4_1_family_radial_frame)
    (basic : T_5_jet_coeff_basic) (clm : T_6_jet_coeff_clm_comp) (ode : T_6_jet_ode_congruent)
    (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum)
    (tail : T_6_3_geometric_tail) (holoderiv : T_holo_series_fderiv)
    (jointFromStorage : LaunchJointFiniteMetricFromItsStorage)
    {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k} {W : CartanGenerationWitness k}
    {F : FiniteGenerationNormalization k} {B : AnalyticGenerationNormalization k}
    {J : CartanMetricJets k}
    (present : IsGenerationPresentation P)
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hW : IsCartanGenerationWitness P a W)
    (hB : IsLaunchAnalyticNormalization P a W B) (hJ : IsCartanMetricJets a W J)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (pre : ∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graphBeforeEvaluation i) →
      F.X N p (.graphBeforeEvaluation i) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.graphBeforeEvaluation i) y)) :
    ∀ (inv' : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv') →
      F.X N p (.density inv') =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv') y) := by
  obtain ⟨_, finite, _⟩ := hF.2.2 N p hp.1
  have pBase := hF.1.2.2 hp.1
  refine launchDensitySlices comp res ring matInv commute reads inv present jointFromStorage
    hF hB N p hp pre ?_
  intro L A transport finiteRead analyticL
  obtain ⟨r, hr, regular, entries⟩ := finiteCartanMetricFrameJets_on_commonBox formal familyFrame
    commute reads basic ring clm ode coeff series tail holoderiv p pBase hW hJ
    transport (F.formalMetric N p) finite finiteRead analyticL
  exact ⟨r, hr, fun i j => ⟨(regular i j).1, (regular i j).2.1⟩, fun x hx i j => (entries x hx i j).1⟩

/-- The card `T_6_3_launch_density_slices_of_storage`. -/
theorem S_6_3_launch_density_slices_of_storage_v1
    (h1 : T_6_3_finite_cartan_metric_frame_jets_on_common_box)
    (h2 : T_6_3_launch_density_slices)
    (h3 : T_6_jet_multivariate_comp_vec)
    (h4 : T_6_jet_trunc_residue)
    (h5 : T_6_jet_trunc_ring_hom)
    (h6 : T_6_jet_trunc_matrix_inv)
    (h7 : T_6_amp_coeff_spatial_deriv)
    (h8 : T_6_jet_coeff_trunc_formula)
    (h9 : T_6_jet_trunc_inv)
    (h10 : T_6_3_metric_coefficient_comparison)
    (h11 : T_4_1_family_radial_frame)
    (h12 : T_5_jet_coeff_basic)
    (h13 : T_6_jet_coeff_clm_comp)
    (h14 : T_6_jet_ode_congruent)
    (h15 : T_6_3_taylor_coeff_bound)
    (h16 : T_6_3_taylor_hasSum)
    (h17 : T_6_3_geometric_tail)
    (h18 : T_holo_series_fderiv)
    (h19 : T_6_3_launch_joint_finite_metric_from_storage) :
    T_6_3_launch_density_slices_of_storage := by
  unfold T_6_3_launch_density_slices_of_storage
  intro k P a E W F B J present hF hW hB hJ N p hp pre
  exact @launchDensitySlicesOfStorage (fun _ _ _ _ _ _ _ _ _ _ _ _ => h1) (by unfold T_6_3_launch_density_slices at h2; intro _c1 _c2 _c3 _c4 _c5 _c6 _c7 a8 a9 a10 a11 a12 a13 a14 a15 _c16 a17 a18 a19 a20 a21 a22 a23; exact @h2 a8 a9 a10 a11 a12 a13 a14 a15 a17 a18 a19 a20 a21 a22 a23) h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 k P a E W F B J present hF hW hB hJ N p hp pre

end ProjectiveTwistorEinsteinGerms.Cards
