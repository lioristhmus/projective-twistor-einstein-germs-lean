module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Amplitude truncation yields a holomorphic `A_N`-valued function in the existing
coefficientwise sense, and commutes with every coefficientwise spatial derivative. -/
def T_6_jet_coeff_spatial_deriv : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (r : ℝ) (F : ℂ × E → ℂ) (N : ℕ),
    IsOpen U → 0 < r → AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ U) →
    JetHolomorphicOn N (fun x => jetTrunc N (fun ε => F (ε, x))) U ∧
    (∀ (m : ℕ) (x : E), x ∈ U → ∀ (v : Fin m → E) (k : ℕ),
      iteratedFDeriv ℂ m (fun y => jetCoeff N (jetTrunc N (fun ε => F (ε, y))) k) x v =
        jetCoeff N (jetTrunc N (fun ε => iteratedFDeriv ℂ m (fun y => F (ε, y)) x v)) k)

end ProjectiveTwistorEinsteinGerms.Cards
