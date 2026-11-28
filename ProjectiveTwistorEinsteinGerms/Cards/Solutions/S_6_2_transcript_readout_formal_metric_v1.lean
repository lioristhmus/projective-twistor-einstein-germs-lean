module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_transcript_readout_formal_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_gf_normal_formal_metric
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section GFTranscriptFormalMetric

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualNonlinearMetricPullback (pullback)
open scoped Topology

/-- The finite marked normal formal metric of the stage readout of the §5 transcript. -/
theorem S_6_2_transcript_readout_formal_metric_v1.transcriptReadoutFormalMetric
    (gfNormalFormalMetric : T_6_2_gf_normal_formal_metric) {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} (hE : HasSec5ExecutionTranscript P a E)
    (hM : HasMarkedReadoutMetrics a E) (p : GenerationParam k) (hp : p ∈ a.base) (N : ℕ) :
    ∃ χ ψ : ℂ × Point → Point,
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
          jetTrunc N (fun e => MvPowerSeries.coeff d (H e i j)) := by
  obtain ⟨hC, -⟩ := hE.2 p hp N
  obtain ⟨⟨hpos, -, -, hana, -⟩, -, -, -, -, hric, hrec⟩ := hC
  obtain ⟨hsym, hmark⟩ := hM p hp N
  have hol : ∀ i j, AnalyticAt ℂ
      (fun z : ℂ × Point => (E.readout N p).lift.rawMetric z.1 z.2 i j) (0, 0) :=
    (hana 0 (Metric.mem_ball_self hpos)).2
  exact gfNormalFormalMetric N (a.label p) (a.input p) _ hol hsym hmark
    (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : MPt) hpos) fun y hy b c => hric y hy b c)
    (fun r a₁ j => (hrec r a₁ j).1) (fun r a₁ j => (hrec r a₁ j).2)

end GFTranscriptFormalMetric

/-- The finite marked normal formal metric of the stage readout of the §5 transcript (`transcriptReadoutFormalMetric`). -/
theorem S_6_2_transcript_readout_formal_metric_v1
    (gfNormalFormalMetric : T_6_2_gf_normal_formal_metric) :
    T_6_2_transcript_readout_formal_metric :=
  S_6_2_transcript_readout_formal_metric_v1.transcriptReadoutFormalMetric gfNormalFormalMetric

end ProjectiveTwistorEinsteinGerms.Cards
