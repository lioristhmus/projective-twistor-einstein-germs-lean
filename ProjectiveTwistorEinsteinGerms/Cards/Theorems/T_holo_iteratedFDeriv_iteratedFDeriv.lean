module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Derivatives of a derivative: if `f` is analytic on an open set `U` and `x ∈ U`, then
the `r`-th derivative at `x`, in the directions `d`, of the function
`y ↦ D^k f(y)(e)` is the `(r + k)`-th derivative of `f` at `x` in the directions `d`
followed by `e` (`Fin.append d e`). -/
def T_holo_iteratedFDeriv_iteratedFDeriv : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ) (U : Set E) (x : E),
    IsOpen U → AnalyticOnNhd ℂ f U → x ∈ U →
      ∀ (r k : ℕ) (d : Fin r → E) (e : Fin k → E),
        iteratedFDeriv ℂ r (fun y => iteratedFDeriv ℂ k f y e) x d =
          iteratedFDeriv ℂ (r + k) f x (Fin.append d e)

end ProjectiveTwistorEinsteinGerms.Cards
