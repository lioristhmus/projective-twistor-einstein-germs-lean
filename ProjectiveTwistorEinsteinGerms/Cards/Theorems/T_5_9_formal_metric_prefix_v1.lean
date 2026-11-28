module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

/-!
# Proposition 5.9 Block I-D Helper Card D4a: Formal Metric & Spatial-Jet Finite Prefix

Pure statement card (zero `T_*` / `C_*` imports) proving two foundational finite-prefix links
used by Block I-D Card D4 (`T_5_9_stored_tuple_prefix_determination_v1`):
1. **Formal metric finite-prefix determination**: if two formal marked geodesic-normal Einstein
   metrics `G₁, G₂` over `JetAlgebra N` satisfy `IsFiniteGenerationMetric N Λ a_k G_k` and
   `(generationPlus a₁ r, generationMinus a₁ r) = (generationPlus a₂ r, generationMinus a₂ r)` for
   all `r ≤ R`, then `MvPowerSeries.coeff d (G₁ i j) = MvPowerSeries.coeff d (G₂ i j)` for all
   multi-indices `d : Index →₀ ℕ` with `d.degree ≤ R + 2`.
2. **Spatial Taylor-jet determination of analytic metric lifts**: if two jointly analytic metric
   families `g₁, g₂ : ℂ → MetricField` at `(0, 0)` have `matrixTaylor` jets matching `G₁, G₂` up
   to spatial multi-index degree `D`, then their `A_N`-truncated metric components satisfy
   `SpatialJetEqAtMarkV2 N D` at `0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- Block I-D Card D4a: finite-prefix determination of the formal normal metric `F.formalMetric`
up to spatial degree `R + 2`, and transfer to `SpatialJetEqAtMarkV2` of jointly analytic
metric lifts `L.metric`. -/
def T_5_9_formal_metric_prefix_v1 : Prop :=
  -- (1) Formal metric coefficients up to degree `R + 2` depend only on free records `r ≤ R`
  (∀ (N R : ℕ) (Λ : ℂ) (a₁ a₂ : OriginalInputRep)
      (G₁ G₂ : FormalNormalMetric.Metric (JetAlgebra N)),
      IsFiniteGenerationMetric N Λ a₁ G₁ →
      IsFiniteGenerationMetric N Λ a₂ G₂ →
      (∀ r ≤ R, generationPlus a₁ r = generationPlus a₂ r ∧
        generationMinus a₁ r = generationMinus a₂ r) →
      ∀ (i j : Index) (d : Index →₀ ℕ), d.degree ≤ R + 2 →
        MvPowerSeries.coeff d (G₁ i j) = MvPowerSeries.coeff d (G₂ i j)) ∧
  -- (2) Formal metric agreement up to degree `D` implies `SpatialJetEqAtMarkV2 N D` for `L.metric`
  (∀ (N D : ℕ) (g₁ g₂ : ℂ → MetricField)
      (G₁ G₂ : FormalNormalMetric.Metric (JetAlgebra N)),
      (∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g₁ u.1 u.2 i j) (0, 0)) →
      (∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g₂ u.1 u.2 i j) (0, 0)) →
      (∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (g₁ ε) h) ∧
        MvPowerSeries.coeff d (G₁ i j) = jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) →
      (∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (g₂ ε) h) ∧
        MvPowerSeries.coeff d (G₂ i j) = jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) →
      (∀ i j (d : Index →₀ ℕ), d.degree ≤ D →
        MvPowerSeries.coeff d (G₁ i j) = MvPowerSeries.coeff d (G₂ i j)) →
      ∀ i j,
        SpatialJetEqAtMarkV2 N D
          (fun x => jetTrunc N (fun ε => g₁ ε x i j))
          (fun x => jetTrunc N (fun ε => g₂ ε x i j)))

end ProjectiveTwistorEinsteinGerms.Cards

end
