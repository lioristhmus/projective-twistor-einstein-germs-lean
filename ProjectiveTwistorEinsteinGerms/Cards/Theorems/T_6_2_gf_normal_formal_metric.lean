module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_finite_spatial_metric_taylor
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMarkedMetricTaylor

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualNonlinearMetricPullback (jacobian pullback)
open ActualMarkedMetricTaylor (matrixTaylor)
open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)
open scoped Topology BigOperators

/-- The finite marked normal formal metric of a corrected stage (`gfNormalFormalMetric`). -/
def T_6_2_gf_normal_formal_metric : Prop :=
  ∀ (N : ℕ)
    (Λ : ℂ)
    (U : OriginalInputRep)
    (g : ℂ → MetricField)
    (_ : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0))
    (_ : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g z.1 z.2 i j = g z.1 z.2 j i)
    (_ : ∀ i j, jetTrunc N (fun e => g e 0 i j) = metricOver (JetAlgebra N) i j)
    (_ : ∀ᶠ y in 𝓝 (0 : Point), ∀ b c : Index,
      jetTrunc N (fun e => generationRicci (g e) y b c) =
        jetTrunc N (fun e => (e * Λ) * g e y b c))
    (_ : ∀ r a₁ j : ℕ,
      jetTrunc N (fun e => residuePlusComp r (germPlusRecord (e * Λ) (g e) r) a₁ j) =
        parameter N * algebraMap ℂ _ (residuePlusComp r (generationPlus U r) a₁ j))
    (_ : ∀ r a₁ j : ℕ,
      jetTrunc N (fun e => residueMinusComp r (germMinusRecord (e * Λ) (g e) r) a₁ j) =
        parameter N * algebraMap ℂ _ (residueMinusComp r (generationMinus U r) a₁ j)),
    (∃ χ ψ : ℂ × Point → Point,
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
      IsFiniteGenerationMetric N Λ U (finiteSpatialMetricTaylor N G) ∧
      ∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ e in 𝓝 (0 : ℂ), ∃ h, H e = ActualMarkedMetricTaylor.matrixTaylor (G e) h) ∧
        MvPowerSeries.coeff d (finiteSpatialMetricTaylor N G i j) =
          jetTrunc N (fun e => MvPowerSeries.coeff d (H e i j)))

end ProjectiveTwistorEinsteinGerms.Cards
