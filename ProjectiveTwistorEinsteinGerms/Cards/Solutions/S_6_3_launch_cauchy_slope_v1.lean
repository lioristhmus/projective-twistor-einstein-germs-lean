module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_cauchy_slope
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_launch_cauchy_slope_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

private theorem tz_cauchySlopeStatement (to8_launchCauchySlopeSlices : (open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric in open scoped Topology in (T_4_2_sky_basic) → (T_4_2_hit_atlas_core) → (T_4_2_sky_branch) → (T_4_2_hit_estimates) → (T_6_jet_multivariate_comp_congruent) → (T_6_jet_multivariate_comp_vec) → (T_6_jet_trunc_ring_hom) → (T_6_amp_coeff_spatial_deriv) → (T_6_jet_coeff_trunc_formula) → ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (IsGenerationPresentation P) → (T_6_3_launch_joint_finite_metric_from_storage) → (IsLaunchFiniteSourceNormalization P a E F) → (IsCartanGenerationWitness P a W) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → (∀ (i : K5Chart) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i false j) →
      F.X N p (.moser i false j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i false j) y)) → (∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graph i) →
      F.X N p (.graph i) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.graph i) y)) → (∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y)) → (∀ (inv : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv) →
      F.X N p (.density inv) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv) y)) → (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
      IsLaunchFiniteMetricTransport N P (a.label p) (F.domain N p) L A →
      (∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
        MvPowerSeries.coeff d (F.formalMetric N p i j) =
          jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) →
      (∀ i j, AnalyticAt ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j) (0, 0)) →
      ∃ r : ℝ, 0 < r ∧
        (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j)
            (ball 0 r ×ˢ ball 0 r) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => W.metric p u.1 u.2 i j)
            (ball 0 r ×ˢ ball 0 r)) ∧
        ∀ x ∈ ball (0 : PlaneWaves.Point) r, ∀ i j,
          jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j)) → ∀ (i : K5Chart), ∀ (x : P9Pt), (x ∈ StoredSkyCore (.cauchy i 1)) → F.X N p (.cauchy i 1) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy i 1) y))) (basic : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates)
    (comp : T_6_jet_multivariate_comp_congruent) (compv : T_6_jet_multivariate_comp_vec)
    (ring : T_6_jet_trunc_ring_hom) (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) : TZCauchySlopeStatement := by
  intro k P a E F W B present joint hF hW hB N p hp hMoser hGraph hEval hDens metric i x hx
  exact to8_launchCauchySlopeSlices basic atlas branch est comp compv ring commute reads present
    joint hF hW hB N p hp hMoser hGraph hEval hDens metric i x hx

/-- The card `T_6_3_launch_cauchy_slope`. -/
theorem S_6_3_launch_cauchy_slope_v1
    (h1 : T_6_3_to8_launch_cauchy_slope_slices)
    (h2 : T_4_2_sky_basic)
    (h3 : T_4_2_hit_atlas_core)
    (h4 : T_4_2_sky_branch)
    (h5 : T_4_2_hit_estimates)
    (h6 : T_6_jet_multivariate_comp_congruent)
    (h7 : T_6_jet_multivariate_comp_vec)
    (h8 : T_6_jet_trunc_ring_hom)
    (h9 : T_6_amp_coeff_spatial_deriv)
    (h10 : T_6_jet_coeff_trunc_formula)
    (_h11 : T_6_3_launch_joint_finite_metric_from_storage) :
    T_6_3_launch_cauchy_slope := by
  unfold T_6_3_launch_cauchy_slope
  exact @tz_cauchySlopeStatement (by unfold T_6_3_to8_launch_cauchy_slope_slices at h1; intro _c1 _c2 _c3 _c4 _c5 _c6 _c7 _c8 _c9 a10 a11 a12 a13 a14 a15 a16 a17 _c18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32; exact @h1 a10 a11 a12 a13 a14 a15 a16 a17 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32) h2 h3 h4 h5 h6 h7 h8 h9 h10

end ProjectiveTwistorEinsteinGerms.Cards
