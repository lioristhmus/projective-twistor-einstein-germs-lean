module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_operator_contact_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set

/-- The F.1 skew lift of the actual corrected stage has analytic order-one
coefficients and is skew in the positive amplitude ideal, on its original
target chart. On independent point edges the same logarithm gives the
negative-exponential transition after the fixed K5 transition. -/
def T_9_7_corrected_stage_log_skew_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k),
    HasSec5ExecutionTranscript P a E →
    ∀ p ∈ a.base, ∀ N : ℕ, ∀ i j : K5Chart,
      let C := E.stage N p
      let U := h5PhaseOver (C.overlap j i)
      let B := f1JetSkewOfLog N (C.logCoeff i j)
      IsOpen U ∧ f1IsConic U ∧
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r B)) ∧
      f1JetInIdeal N U B ∧ f1JetEqOn N U (f1JetAdjoint N 1 B) (f1JetNeg N B) ∧
      (∀ r ≤ N, ∀ q ∈ U, f1Principal 1 (f1JetCoeff N r B) q =
        if r = 0 then 0 else f1HomLift (C.logCoeff i j r) q) ∧
      (P.independent i j → ∀ z ∈ C.overlap i j, ∀ d : Fin 5,
        C.point i j z d = generationPointFromLog N (C.logCoeff i j) i j z d)

end ProjectiveTwistorEinsteinGerms.Cards

end
