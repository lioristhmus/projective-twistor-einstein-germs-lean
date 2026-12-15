module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Asymptotics
open scoped Topology

/-- Banach chart for a nonlinear cocycle equation, with an assigned
linear marking. For application to H.3, the differential of the overlap
defect has image the linear cocycles. A finite collection of markings b
coordinates its kernel. The result constructs a convergent family q,
identifies its derivative, and classifies every sufficiently close
solution, including jointly analytic families of solutions. -/
def T_h_3_cocycle_chart_v4 : Prop :=
  ∀ {P E F G : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (f : E → F) (L : F →L[ℂ] G) (b : E →L[ℂ] P),
    AnalyticAt ℂ f 0 → f 0 = 0 →
    ((fun x => L (f x)) =O[𝓝 0] fun x => ‖x‖ * ‖f x‖) →
    (∀ y, L y = 0 ↔ ∃ x, fderiv ℂ f 0 x = y) →
    (∀ t, ∃! x, fderiv ℂ f 0 x = 0 ∧ b x = t) →
    ∃ q : P → E, AnalyticAt ℂ q 0 ∧ q 0 = 0 ∧
      (∀ t, fderiv ℂ f 0 (fderiv ℂ q 0 t) = 0 ∧ b (fderiv ℂ q 0 t) = t) ∧
      (∀ᶠ t in 𝓝 0, f (q t) = 0 ∧ b (q t) = t) ∧
      (∀ᶠ x in 𝓝 0, f x = 0 → q (b x) = x) ∧
      ∀ {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
        (u : U → E), AnalyticAt ℂ u 0 → u 0 = 0 → (∀ᶠ z in 𝓝 0, f (u z) = 0) →
        AnalyticAt ℂ (b ∘ u) 0 ∧ (b ∘ u) 0 = 0 ∧
        q ∘ (b ∘ u) =ᶠ[𝓝 0] u ∧
        ∀ v : U → P, ContinuousAt v 0 → v 0 = 0 →
          q ∘ v =ᶠ[𝓝 0] u → v =ᶠ[𝓝 0] b ∘ u

end ProjectiveTwistorEinsteinGerms.Cards
