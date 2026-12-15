module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Asymptotics
open scoped Topology

/-- Analytic deformations with a prescribed linear slice, for use in H.3.
The defect map f may take values outside the linear cocycle space ker L.
Only its lowest nonzero jet along a trial family has to lie in that space.
The bounded right inverse S is defined on ker L alone. No nonlinear
solutions, or projection onto ker L, are required as inputs. -/
def T_h_3_cocycle_implicit_v4 : Prop :=
  ∀ {P E F G : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (f : E → F) (L : F →L[ℂ] G) (S : LinearMap.ker L.toLinearMap →L[ℂ] E)
    (A : P →L[ℂ] E) (b : E →L[ℂ] P),
    AnalyticAt ℂ f 0 → f 0 = 0 →
    ((fun x => L (f x)) =O[𝓝 0] fun x => ‖x‖ * ‖f x‖) →
    (∀ y, fderiv ℂ f 0 (S y) = y.val) →
    (∀ t, fderiv ℂ f 0 (A t) = 0) →
    (∀ y, b (S y) = 0) → (∀ t, b (A t) = t) →
    ∃ q : P → E, AnalyticAt ℂ q 0 ∧ q 0 = 0 ∧ HasFDerivAt q A 0 ∧
      ∀ᶠ t in 𝓝 0, f (q t) = 0 ∧ b (q t) = t

end ProjectiveTwistorEinsteinGerms.Cards
