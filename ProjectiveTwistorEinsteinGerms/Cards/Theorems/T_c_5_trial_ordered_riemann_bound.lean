module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets ActualMetricCovariantSlotCommutator ActualFullRiemannJets Metric

/-- Factorial bounds for all ordered curvature jets of an arbitrary analytic,
nondegenerate metric. The constants depend only on the spatial radius and
bounds on the zeroth curvature and Christoffel symbols. -/
def T_c_5_trial_ordered_riemann_bound : Prop :=
  ∀ (g : MetricField) (R M G : ℝ),
    (0 < R) →
    (0 ≤ M) →
    (0 ≤ G) →
    (∀ x ∈ ball (0 : Point) R, ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) →
    (∀ x ∈ ball (0 : Point) R, (g x).det ≠ 0) →
    (∀ x ∈ ball (0 : Point) R, ∀ v, ‖riemannJet g 0 x v‖ ≤ M) →
    (∀ x ∈ ball (0 : Point) R, ∀ a b c, ‖connection g (ordinaryMetricInverse g) x a b c‖ ≤ G) →
    ∀ (n : ℕ) (v : Slots n → Index),
    (‖riemannJet g n 0 v‖ ≤ (n.factorial:ℝ)*(M*Real.exp 1)*(Real.exp 1*(R⁻¹+16*G))^n)

end ProjectiveTwistorEinsteinGerms.Cards
