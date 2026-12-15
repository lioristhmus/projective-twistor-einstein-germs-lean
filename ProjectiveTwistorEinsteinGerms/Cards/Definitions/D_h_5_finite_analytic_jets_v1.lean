module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Equality of finite Fréchet jets of two analytic germs. -/
def h5JetEq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (k : ℕ) (x : E) (f g : E → F) : Prop :=
  AnalyticAt ℂ f x ∧ AnalyticAt ℂ g x ∧
    ∀ j ≤ k, iteratedFDeriv ℂ j f x = iteratedFDeriv ℂ j g x

end ProjectiveTwistorEinsteinGerms.Cards
end
