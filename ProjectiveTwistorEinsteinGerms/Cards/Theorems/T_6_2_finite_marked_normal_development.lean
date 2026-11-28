module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_finite_spatial_metric_taylor
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualNonlinearMetricPullback (jacobian pullback)
open scoped Topology BigOperators

/-- Develop the jointly analytic raw metric in the marked frame (`finiteMarkedNormalDevelopment`). -/
def T_6_2_finite_marked_normal_development : Prop :=
  ∀ (N : ℕ)
    (g : ℂ → MetricField)
    (_ : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) (0, 0))
    (_ : ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g u.1 u.2 i j = g u.1 u.2 j i)
    (_ : (g 0 0).det ≠ 0)
    (_ : ∀ i j, jetTrunc N (fun e => g e 0 i j) = metricOver (JetAlgebra N) i j),
    (∃ (χ ψ : ℂ × Point → Point),
      AnalyticAt ℂ χ (0, 0) ∧ AnalyticAt ℂ ψ (0, 0) ∧
      (∀ᶠ e in 𝓝 (0 : ℂ), χ (e, 0) = 0 ∧ ψ (e, 0) = 0 ∧
        HasFDerivAt (fun x => χ (e, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
        HasFDerivAt (fun x => ψ (e, x)) (ContinuousLinearMap.id ℂ Point) 0) ∧
      (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ψ (z.1, χ z) = z.2 ∧ χ (z.1, ψ z) = z.2) ∧
      (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
        let γ := fun t : ℂ => χ (z.1, t • z.2)
        HasDerivAt (deriv γ) (fun m => -(∑ a : Index, ∑ b : Index,
          connection (g z.1) (ordinaryMetricInverse (g z.1)) (χ z) a b m *
            deriv γ 1 a * deriv γ 1 b)) 1) ∧
      let G := fun e => pullback (fun x => χ (e, x)) (g e)
      (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => G z.1 z.2 i j) (0, 0)) ∧
      FormalNormalMetric.IsMarkedMetric (finiteSpatialMetricTaylor N G) ∧
      FormalNormalMetric.GeodesicNormal (finiteSpatialMetricTaylor N G))

end ProjectiveTwistorEinsteinGerms.Cards
