module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_finite_side_interfaces_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude
open ActualNonlinearMetricPullback (pullback)
open scoped Topology

/-- Conjunct (c) of the metric transport with the Cartan metric (`fnc_transport_c_cartan` of
finite-normalization-cartan v007): the readout raw metric of `C_N` is, to order `N`, the pullback
of the Cartan metric by the inverse `ψ` of the normal development `χ` of the readout metric. -/
def T_6_2_transport_c_cartan : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {W : CartanGenerationWitness k} {J : CartanMetricJets k},
    HasSec5ExecutionTranscript P a E → HasMarkedReadoutMetrics a E →
    IsCartanGenerationWitness P a W → IsCartanMetricJets a W J →
    ∀ (p : GenerationParam k), p ∈ a.base → ∀ (N : ℕ),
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
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0 : Point) r, ∀ a b : Index,
        jetTrunc N (fun ε => (E.readout N p).lift.rawMetric ε x a b) =
          jetTrunc N (fun ε => pullback (fun y => ψ (ε, y)) (W.metric p ε) x a b)

end ProjectiveTwistorEinsteinGerms.Cards
