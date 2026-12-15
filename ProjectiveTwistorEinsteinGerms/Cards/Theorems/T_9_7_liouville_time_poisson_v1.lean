module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped BigOperators

/-- The exact Liouville identity of an analytic phase family determines its
input-side Hamiltonian and the sign of its pullback evolution. -/
def T_9_7_liouville_time_poisson_v1 : Prop :=
  ∀ (D : Set (ℂ × F1PhasePt)) (Φ : ℂ × F1PhasePt → F1PhasePt),
    IsOpen D → AnalyticOnNhd ℂ Φ D →
    (∀ x ∈ D, ∀ v : F1PhasePt,
      (∑ i : Fin 3, (Φ x).2 i * (fderiv ℂ Φ x (0, v)).1 i) = ∑ i : Fin 3, x.2.2 i * v.1 i) →
    let H := fun x : ℂ × F1PhasePt => ∑ i : Fin 3, (Φ x).2 i * (fderiv ℂ Φ x (1, 0)).1 i
    AnalyticOnNhd ℂ H D ∧
    ∀ (s : ℂ) (q : F1PhasePt), (s, q) ∈ D → ∀ i : Fin 3,
      HasDerivAt (fun τ => (Φ (τ, q)).1 i)
        (f1Poisson (fun w => H (s, w)) (fun w => (Φ (s, w)).1 i) q) s ∧
      HasDerivAt (fun τ => (Φ (τ, q)).2 i)
        (f1Poisson (fun w => H (s, w)) (fun w => (Φ (s, w)).2 i) q) s

end ProjectiveTwistorEinsteinGerms.Cards

end
