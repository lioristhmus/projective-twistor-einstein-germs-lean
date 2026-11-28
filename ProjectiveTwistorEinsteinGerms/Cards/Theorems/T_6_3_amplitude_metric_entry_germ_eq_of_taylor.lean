module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (§6.3): for `f`, `g` analytic on `|ε| < r` times an open `U ∋ 0`,
if every spatial Taylor coefficient of their slices has the same amplitude truncation in `A_N`,
then the spatial germs at `0` of the amplitude truncations of `f` and `g` agree. -/
def T_6_3_amplitude_metric_entry_germ_eq_of_taylor : Prop :=
  ∀ (N : ℕ) {U : Set Point} {r : ℝ}, IsOpen U → (0 : Point) ∈ U → 0 < r →
    ∀ (f g : ℂ × Point → ℂ),
    AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r ×ˢ U) →
    AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) r ×ˢ U) →
    (∀ d : Index →₀ ℕ, jetTrunc N (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice f ε)) =
      jetTrunc N (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice g ε))) →
    (fun x => jetTrunc N (fun ε => f (ε, x))) =ᶠ[𝓝 (0 : Point)]
      (fun x => jetTrunc N (fun ε => g (ε, x)))

end ProjectiveTwistorEinsteinGerms.Cards
