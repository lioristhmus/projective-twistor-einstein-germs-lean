module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to5_launch_cauchy_slope_field
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to5_sky_kod_eq_graph_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to5_velocity_eq_field
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- 筋 (e): the slope of the stored Cauchy state at one amplitude is the derivative of the
density along the stored ray field at the stored start. Hypotheses beyond one amplitude of the
normalization: the chart point is well inside (`hsmall`), the density is differentiable at the
start, the local inverse `ψ` of the launch label through `(x₀, q_z)` (K2), the analyticity of the
stored graph there, K1 near `x₀` (`hcomp`, `hinj`), and 筋 (a) `hOnGraph`: `z = j¹f_{i,x₀}(q_z)`. -/
private theorem to5_launchCauchySlope_field (to5_skyKod_eq_graph_fderiv : T_6_3_to5_sky_kod_eq_graph_fderiv) (to5_velocity_eq_field : T_6_3_to5_velocity_eq_field) {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {phys S : RayTuple K5Chart} {g : MetricField}
    (hN : IsLaunchChartNormalization P D Y phys S) (hG : IsStoredRayGeometry D Y S)
    (hFr : IsLaunchFreshStoredOptics P D Y S g) (hAux : IsPrescribedAuxiliaryMetric D Y g)
    (i : K5Chart) (z : P9Pt) (hz : z ∈ D.chart i)
    (hsmall : ‖launchRayStart P Y i z‖ < D.pointRadius / 2)
    (hσ : DifferentiableAt ℂ (fun y : MPt => Y (.density false) y) (launchRayStart P Y i z))
    {ψ : MPt → K5Dir} (hψ : DifferentiableAt ℂ ψ (launchRayStart P Y i z))
    (hψ0 : ψ (launchRayStart P Y i z) = launchRayAngle z)
    (hq : ‖launchRayAngle z‖ < D.directionRadius)
    (hinv : ∀ᶠ x in 𝓝 (launchRayStart P Y i z), generationLaunchLabel Y i x (ψ x) =
      generationLaunchLabel Y i (launchRayStart P Y i z) (launchRayAngle z))
    (hf : AnalyticAt ℂ (fun y : MPt × K5Dir => Y (.graph i) y)
      (launchRayStart P Y i z, launchRayAngle z))
    (hOnGraph : z = k5Jet1 (fun q' => Y (.graph i) (launchRayStart P Y i z, q'))
      (launchRayAngle z)) :
    match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      (∀ᶠ x in 𝓝 (launchRayStart P Y i z), IsSkyChartCompatible O φ (Q x)) →
      (∀ a b u a' b' u', AtlasSame O φ (Q (launchRayStart P Y i z) a b u)
        (Q (launchRayStart P Y i z) a' b' u') → P1P1Same a b u a' b' u') →
      Y (.cauchy i 1) z = fderiv ℂ (fun y : MPt => Y (.density false) y) (launchRayStart P Y i z)
        (launchRayField Y g i (launchRayAngle z) (launchRayStart P Y i z)) := by
  have hball' : launchRayStart P Y i z ∈ Metric.ball (0 : MPt) D.pointRadius := by
    rw [mem_ball_zero_iff]
    linarith [norm_nonneg (launchRayStart P Y i z)]
  have hKod := to5_skyKod_eq_graph_fderiv hN hG i hball' hψ hψ0 hq hinv hf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := phys
  obtain ⟨U, O, φ, _, _, _, _, _, _, _, _⟩ := S
  intro hcomp hinj
  obtain ⟨-, -, hball⟩ := hN
  obtain ⟨hU, -, -, -, -, -, -, hAtlas, -⟩ := hG
  obtain ⟨-, -, hdiag, -⟩ := hAtlas
  have hzU : z ∈ U i := by
    rw [hU]
    exact hz
  have hzO : z ∈ O i i := by
    rw [(hdiag i).1]
    exact hzU
  have hφ : φ i i z = z := (hdiag i).2 z hzU
  obtain ⟨A, B, x, w, _, _, V, _, _, _, si, _, htsg, -, -, hFund, h0, -, hode, -, -, -, hsiJet,
    hsi, -, -, -, hconf⟩ := hFr i i z hzO
  obtain ⟨-, -, hVo, hxd, -, -, htraj⟩ := htsg
  have hV0 : (0 : ℂ) ∈ V := hFund.2.1
  have hx0 : x 0 ∈ Metric.ball (0 : MPt) D.pointRadius :=
    (hconf hsmall (by rw [hφ]; exact hsmall)).2 0 hV0
  have hx0eq : x 0 = launchRayStart P Y i z := by
    rw [launchRayStart, ← h0]
    exact ((hball (x 0) hx0).1).symm
  obtain ⟨hinch, hcoord, -⟩ := htraj 0 hV0
  rw [hx0eq] at hinch hcoord
  have hxdiff : DifferentiableAt ℂ x 0 := (hxd 0 hV0).differentiableAt (hVo.mem_nhds hV0)
  have hslope : opticalCauchyJet (Y (.density false) ∘ x) 0 1 = Y (.cauchy i 1) z :=
    congrFun (hsiJet.symm.trans hsi) 1
  have hchain : deriv ((fun y : MPt => Y (.density false) y) ∘ x) 0 =
      fderiv ℂ (fun y : MPt => Y (.density false) y) (x 0) (deriv x 0) :=
    fderiv_comp_deriv_of_eq 0 hσ hxdiff hx0eq.symm
  have hvel : deriv x 0 = launchRayField Y g i (launchRayAngle z) (launchRayStart P Y i z) := by
    unfold launchRayField
    apply to5_velocity_eq_field ((hAux _ hball').1)
    intro k
    have hk := hode 0 hV0 (Pi.single k 1)
    rw [hx0eq] at hk
    rw [hKod hcomp hinj A B (w 0) hinch (hcoord.trans hOnGraph) (Pi.single k 1)] at hk
    exact hk
  rw [← hslope, ← hvel, ← hx0eq]
  exact hchain

/-- The card `T_6_3_to5_launch_cauchy_slope_field`. -/
theorem S_6_3_to5_launch_cauchy_slope_field_v1
    (h1 : T_6_3_to5_sky_kod_eq_graph_fderiv)
    (h2 : T_6_3_to5_velocity_eq_field) :
    T_6_3_to5_launch_cauchy_slope_field := by
  unfold T_6_3_to5_launch_cauchy_slope_field
  intro P D Y phys S g hN hG hFr hAux i z hz hsmall hσ ψ hψ hψ0 hq hinv hf hOnGraph
  exact @to5_launchCauchySlope_field h1 h2 P D Y phys S g hN hG hFr hAux i z hz hsmall hσ ψ hψ hψ0 hq hinv hf hOnGraph

end ProjectiveTwistorEinsteinGerms.Cards
