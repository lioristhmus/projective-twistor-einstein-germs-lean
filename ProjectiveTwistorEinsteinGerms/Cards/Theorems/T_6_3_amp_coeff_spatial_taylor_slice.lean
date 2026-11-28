module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (§6.3): the amplitude Taylor coefficient and the spatial Taylor
coefficient commute. For `f` analytic on `|ε| < r` times an open `U ∋ 0`, the `k`-th amplitude
coefficient of the `d`-th spatial Taylor coefficient of the slices equals the `d`-th spatial
Taylor coefficient of the `k`-th amplitude coefficient, for every analyticity proof `hA` of the
latter at the origin. -/
def T_6_3_amp_coeff_spatial_taylor_slice : Prop :=
  ∀ {U : Set Point} {r : ℝ}, IsOpen U → (0 : Point) ∈ U → 0 < r →
    ∀ (k : ℕ) (d : Index →₀ ℕ) (f : ℂ × Point → ℂ),
    AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r ×ˢ U) →
    ∀ (hA : AnalyticAt ℂ (fun x => ampTaylorCoeff (fun ε => f (ε, x)) k) 0),
    ampTaylorCoeff (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice f ε)) k =
      MvPowerSeries.coeff d (ActualSpinTaylor.taylor
        (fun x => ampTaylorCoeff (fun ε => f (ε, x)) k) hA)

end ProjectiveTwistorEinsteinGerms.Cards
