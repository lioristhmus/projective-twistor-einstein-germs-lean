module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A finite-dimensional analytic immersion has an adapted analytic
chart obtained from its actual parametrization and a normal complement. -/
def T_d_1_analytic_immersion_adapted_chart : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [Module.Finite ℂ E] [Module.Finite ℂ F]
    (f : E → F) (q : E), AnalyticAt ℂ f q → Function.Injective (fderiv ℂ f q) →
    ∃ (N : Submodule ℂ F) (e : OpenPartialHomeomorph (E × N) F),
      Module.finrank ℂ E + Module.finrank ℂ N = Module.finrank ℂ F ∧
      (q, 0) ∈ e.source ∧
      (∀ p : E × N, e p = f p.1 + p.2.val) ∧
      (∀ p ∈ e.source, AnalyticAt ℂ e p) ∧
      (∀ y ∈ e.target, AnalyticAt ℂ e.symm y) ∧
      ∀ y ∈ e.target, (e.symm y).2 = 0 ↔ ∃ x : E, (x, 0) ∈ e.source ∧ y = f x

end ProjectiveTwistorEinsteinGerms.Cards
