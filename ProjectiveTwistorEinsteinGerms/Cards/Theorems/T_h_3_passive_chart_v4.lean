module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Asymptotics
open scoped Topology

/-- The parameter version of the cocycle implicit theorem. A passive
parameter is left unchanged. Only the derivative in the vertical variable
has to be exact modulo the indicated marking. -/
def T_h_3_passive_chart_v4 : Prop :=
  ∀ {W P E F G : Type}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (f : W × E → F) (L : F →L[ℂ] G) (b : E →L[ℂ] P),
    AnalyticAt ℂ f 0 → f 0 = 0 →
    ((fun x => L (f x)) =O[𝓝 0] fun x => ‖x‖ * ‖f x‖) →
    (∀ y, L y = 0 ↔ ∃ x, fderiv ℂ f 0 (0,x) = y) →
    (∀ t, ∃! x, fderiv ℂ f 0 (0,x) = 0 ∧ b x = t) →
    ∃ q : W × P → E, AnalyticAt ℂ q 0 ∧ q 0 = 0 ∧
      (∀ t : W × P, fderiv ℂ f 0 (t.1, fderiv ℂ q 0 t) = 0 ∧ b (fderiv ℂ q 0 t) = t.2) ∧
      (∀ᶠ t in 𝓝 0, f (t.1,q t) = 0 ∧ b (q t) = t.2) ∧
      (∀ᶠ x in 𝓝 0, f x = 0 → q (x.1,b x.2) = x.2)

end ProjectiveTwistorEinsteinGerms.Cards
