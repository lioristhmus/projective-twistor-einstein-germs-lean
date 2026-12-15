module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology BigOperators Matrix

/-- A family of scalar linear observations may have arbitrarily many
rows and each row need only be available on its own parameter germ.
If their central homogeneous equations separate vectors, one finite
analytic reconstruction suffices on a common neighborhood for every
solution of the varying equations. -/
def T_4_3_analytic_linear_observation_v4 : Prop :=
  ∀ {P ι J : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [Fintype J] [DecidableEq J] (p : P)
    (A : ι → P → J → ℂ) (b : ι → P → ℂ) (OK : P → (J → ℂ) → Prop),
    (∀ i j, AnalyticAt ℂ (fun y => A i y j) p) →
    (∀ i, AnalyticAt ℂ (b i) p) →
    (∀ i, ∀ᶠ y in 𝓝 p, ∀ x, OK y x → ∑ j, A i y j * x j = b i y) →
    (∀ x : J → ℂ, (∀ i, ∑ j, A i p j * x j = 0) → x = 0) →
    ∃ f : P → J → ℂ, AnalyticAt ℂ f p ∧ ∀ᶠ y in 𝓝 p, ∀ x, OK y x → f y = x

end ProjectiveTwistorEinsteinGerms.Cards
