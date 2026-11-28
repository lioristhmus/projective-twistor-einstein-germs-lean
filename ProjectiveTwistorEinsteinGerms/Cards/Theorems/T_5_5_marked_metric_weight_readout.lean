module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_geometry

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves ActualSpinTaylor ActualMarkedMetricTaylor
open CoordinateFields ActualMetricCovariantSlotCommutator Amplitude MvPowerSeries Filter
open scoped BigOperators Topology

/-- Internal auxiliary card (Theorems 5.5, 6.3): for a jointly holomorphic, invertible and
nearby-symmetric metric family `M(e,x)`, its finite stage `g` (each entry's spatial Taylor
coefficients truncated in amplitude to `A_{N+1}`) is invertible, and evaluating the degree-`d`
highest-amplitude polynomial of the trace-free Schouten tensor of `g` at `v` gives
`[e^{N+1}][t^d] P°(M(e,·))_{ab}(t v)`. -/
def T_5_5_marked_metric_weight_readout : Prop :=
  ∀ (N d : ℕ) (M : MarkedTrial.MetricFamily), MarkedTrial.JointMetric M →
    (M (0,0)).det ≠ 0 → (∀ᶠ p in 𝓝 (0,0), ∀ i j, M p i j = M p j i) →
    (let g : MarkedTrial.Metric N := Matrix.of fun i j => MarkedTrial.finiteTaylor N (fun p => M p i j)
     IsUnit g.det ∧ ∀ a b v, MvPolynomial.eval v (MarkedTrial.weight d (MarkedTrial.trialP g a b)) =
       ampTaylorCoeff (fun e => ampTaylorCoeff (fun t : ℂ => MarkedTrial.actualP M a b (e,t • v)) d) (N+1))

end ProjectiveTwistorEinsteinGerms.Cards
