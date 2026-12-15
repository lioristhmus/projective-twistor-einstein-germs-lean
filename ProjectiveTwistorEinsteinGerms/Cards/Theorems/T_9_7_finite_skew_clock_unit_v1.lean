module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Set

/-- The vertex unit with the fixed skew lift on the scalar clock coefficients
has the analytic inverse and the skew logarithm of the same fundamental unit. -/
def T_9_7_finite_skew_clock_unit_v1 : Prop :=
  ∀ (N : ℕ) (U : Set F1PhasePt) (r : ℝ) (K : ℂ × F1PhasePt → ℂ),
    let b := fun k => f1OfDrop 1 (f1SkewLift (fun q => ampTaylorCoeff (fun a => K (a,q)) k))
    let V := f4FiniteFundUnit N b
    0 < r → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
    AnalyticOnNhd ℂ K (ball (0 : ℂ) r ×ˢ U) →
    (∀ a ∈ ball (0 : ℂ) r, f1IsHomog 1 U (fun q => K (a,q))) →
    (∀ k ≤ N, f1ZIsAnalytic N U (f1JetCoeff N k V)) ∧
    f1JetIsUnitary N N U V ∧
    ∃ X : F1JetSym N,
      (∀ k ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N k X)) ∧
      f1JetInIdeal N U X ∧
      f1JetEqOn N U (f1JetAdjoint N 1 X) (f1JetNeg N X) ∧
      f1JetEqOn N U (f1JetExp N X) V

end ProjectiveTwistorEinsteinGerms.Cards

end
