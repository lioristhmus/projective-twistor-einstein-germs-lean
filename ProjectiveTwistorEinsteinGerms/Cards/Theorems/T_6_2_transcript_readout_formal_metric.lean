module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_finite_side_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_finite_spatial_metric_taylor

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualNonlinearMetricPullback (pullback)
open scoped Topology

/-- The finite marked normal formal metric of the stage readout of the §5 transcript (`transcriptReadoutFormalMetric`). -/
def T_6_2_transcript_readout_formal_metric : Prop :=
  ∀ {k : ℕ}
    {P : GenerationPresentation}
    {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k}
    (_ : HasSec5ExecutionTranscript P a E)
    (_ : HasMarkedReadoutMetrics a E)
    (p : GenerationParam k)
    (_ : p ∈ a.base)
    (N : ℕ),
    (∃ χ ψ : ℂ × Point → Point,
      AnalyticAt ℂ χ (0, 0) ∧ AnalyticAt ℂ ψ (0, 0) ∧
      (∀ᶠ e in 𝓝 (0 : ℂ), χ (e, 0) = 0 ∧ ψ (e, 0) = 0 ∧
        HasFDerivAt (fun x => χ (e, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
        HasFDerivAt (fun x => ψ (e, x)) (ContinuousLinearMap.id ℂ Point) 0) ∧
      (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ψ (z.1, χ z) = z.2 ∧ χ (z.1, ψ z) = z.2) ∧
      (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
        let γ := fun t : ℂ => χ (z.1, t • z.2)
        HasDerivAt (deriv γ) (fun m => -(∑ a : Index, ∑ b : Index,
          connection ((E.readout N p).lift.rawMetric z.1)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
              ((E.readout N p).lift.rawMetric z.1)) (χ z) a b m *
            deriv γ 1 a * deriv γ 1 b)) 1) ∧
      let G := fun e => pullback (fun x => χ (e, x)) ((E.readout N p).lift.rawMetric e)
      IsFiniteGenerationMetric N (a.label p) (a.input p) (finiteSpatialMetricTaylor N G) ∧
      ∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ e in 𝓝 (0 : ℂ), ∃ h, H e = ActualMarkedMetricTaylor.matrixTaylor (G e) h) ∧
        MvPowerSeries.coeff d (finiteSpatialMetricTaylor N G i j) =
          jetTrunc N (fun e => MvPowerSeries.coeff d (H e i j)))

end ProjectiveTwistorEinsteinGerms.Cards
