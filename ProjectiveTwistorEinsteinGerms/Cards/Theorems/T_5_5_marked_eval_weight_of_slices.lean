module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_series

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves ActualSpinTaylor Amplitude MvPowerSeries Filter
open scoped Topology BigOperators

/-- Internal auxiliary card (Theorems 5.5, 6.3): if the spatial slices are analytic near
amplitude zero and every spatial coefficient is analytic in amplitude, evaluating the
degree-`d` highest-amplitude polynomial of the finite stage at `v` gives the nested
coefficient `[e^{N+1}][t^d] F(e, t v)`. -/
def T_5_5_marked_eval_weight_of_slices : Prop :=
  ∀ (N d : ℕ) (F : MarkedTrial.Family),
    (∀ᶠ e : ℂ in 𝓝 0, AnalyticAt ℂ (fun x : Point => F (e,x)) 0) →
    (∀ α, AnalyticAt ℂ (fun e => MvPowerSeries.coeff α (MarkedTrial.spaceSeries F e)) 0) →
    ∀ (v : Point),
      MvPolynomial.eval v (MarkedTrial.weight d (MarkedTrial.finiteTaylor N F)) =
        ampTaylorCoeff (fun e => ampTaylorCoeff (fun t : ℂ => F (e,t • v)) d) (N+1)

end ProjectiveTwistorEinsteinGerms.Cards
