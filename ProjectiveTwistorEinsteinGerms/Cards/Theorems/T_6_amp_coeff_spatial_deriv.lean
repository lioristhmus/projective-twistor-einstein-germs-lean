module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Every amplitude coefficient of a jointly analytic scalar family is analytic in the
spatial variable. All orders of spatial differentiation commute with taking that coefficient. -/
def T_6_amp_coeff_spatial_deriv : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (r : ℝ) (F : ℂ × E → ℂ),
    IsOpen U → 0 < r → AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ U) →
    (∀ k : ℕ, AnalyticOnNhd ℂ (fun x => ampTaylorCoeff (fun ε => F (ε, x)) k) U) ∧
    (∀ (k m : ℕ) (x : E), x ∈ U → ∀ v : Fin m → E,
      iteratedFDeriv ℂ m (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) x v =
        ampTaylorCoeff (fun ε => iteratedFDeriv ℂ m (fun y => F (ε, y)) x v) k)

end ProjectiveTwistorEinsteinGerms.Cards
