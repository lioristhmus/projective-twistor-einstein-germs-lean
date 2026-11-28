module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The normal development of a marked analytic metric family is the time-one map of a geodesic
flow (`fnc3_expFlow_core` of finite-normalization-cartan v010). -/
def T_6_2_exp_flow_core : Prop :=
  ∀ (g : ℂ → MetricField) (χ : ℂ × Point → Point),
    (∀ a b, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 a b) (0, 0)) →
    (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : Point)), ∀ a b : Index, g q.1 q.2 a b = g q.1 q.2 b a) →
    (g 0 0).det ≠ 0 → AnalyticAt ℂ χ (0, 0) →
    (∀ᶠ e in 𝓝 (0 : ℂ), χ (e, 0) = 0 ∧
      HasFDerivAt (fun x => χ (e, x)) (ContinuousLinearMap.id ℂ Point) 0) →
    (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      HasDerivAt (deriv fun t : ℂ => χ (z.1, t • z.2))
        (-christoffelAction (g z.1) (χ z) (deriv (fun t : ℂ => χ (z.1, t • z.2)) 1)
          (deriv (fun t : ℂ => χ (z.1, t • z.2)) 1)) 1) →
    ∃ (γ : ℂ → Point → Point → ℂ → Point) (ρ K T : ℝ), 0 < ρ ∧ 0 < K ∧ 1 < T ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), IsGeodesicFlowOn (g ε) ρ K T (γ ε)) ∧
      ∀ x ∈ Metric.ball (0 : Point) K, ∀ᶠ ε in 𝓝 (0 : ℂ), γ ε 0 x 1 = χ (ε, x)

end ProjectiveTwistorEinsteinGerms.Cards
