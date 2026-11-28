module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Filter
open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)
open GenericAnalyticGeodesic (inverseField)
open scoped Topology

/-- Equality of the metric Taylor data gives equality of the actual raised
Christoffel coefficients as amplitude jets on a common open neighborhood. -/
def T_6_3_actual_connection_jets_eq_of_spatial_taylor : Prop :=
  ∀ (N : ℕ), ∀ (g : ℂ → MetricField), ∀ (h : ℂ → MetricField), ∀ {U : Set Point}, ∀ {r : ℝ}, (IsOpen U) → ((0 : Point) ∈ U) → (0 < r) → (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × Point => g u.1 u.2 i j)
      (Metric.ball 0 r ×ˢ U)) → (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × Point => h u.1 u.2 i j)
      (Metric.ball 0 r ×ˢ U)) → ((g 0 0).det ≠ 0) → ((h 0 0).det ≠ 0) → (∀ (i j : Index) (b : Index →₀ ℕ),
      jetTrunc N (fun ε => MvPowerSeries.coeff b
        (spatialTaylorSlice (fun u => g u.1 u.2 i j) ε)) =
      jetTrunc N (fun ε => MvPowerSeries.coeff b
        (spatialTaylorSlice (fun u => h u.1 u.2 i j) ε))) → ∀ᶠ x in 𝓝 (0 : Point), ∀ a b m : Index,
      jetTrunc N (fun ε => connection (g ε) (inverseField g ε) x a b m) =
      jetTrunc N (fun ε => connection (h ε) (inverseField h ε) x a b m)

end ProjectiveTwistorEinsteinGerms.Cards
